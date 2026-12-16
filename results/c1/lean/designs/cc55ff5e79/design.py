"""Golden implementation of the accelerator slot `accel_core`: Y = X · W behind two tile-row read channels and one
tile-row write channel (interface: SPEC.md).

The simplest correct design: one n×n×n MMAC tile engine (the library's MatmulAccumulateComponent, signed), output-
stationary, inner-product order, one outstanding request per read channel, hold-on-stall. All control is ordinary
logic (counters and a five-state FSM); there is no schedule table.

    for I in 0..T/n:                       # output tile row
      for J in 0..D'/n:                    # output tile column      (acc is stationary)
        for L in 0..D/n:                   # reduction tile
          for r in 0..n:  request X row (I*n+r, chunk L) and W row (L*n+r, chunk J); wait for both responses
          acc = PE(A_buf, B_buf, L == 0 ? 0 : acc)
        for r in 0..n:    write Y row (I*n+r, chunk J) = acc row r; wait for wr_ready
    done

Cycles from reset release to done with the deterministic environment (read latency 1, wr_ready always high):
(T/n)(D'/n) · ((D/n)(2n+1) + n), e.g. 88 at 8³ and 640 at 16³ with n = 4.

usage: golden.py [--T 8 --D 8 --DP 8 --n 4 --w 4] [-o design.v]      (module name: accel_core)
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass

from spire import Bool, Component, IORecord, Input, Output, UInt
from spire.arithmetic.int_arithmetic_config import AdderConfig, MultiplierConfig
from spire.arithmetic.int_multipliers.eval.multiplier_stage_options_demo_lib import TwoInputAritEncodings
from spire.arithmetic.int_multipliers.eval.testvector_generation import Encoding
from spire.composite.array import Array
from spire.control_structures import case_, default, else_, if_, switch_
from spire.cores.matmul_accumulate.matmul_accumulate_core import (MatmulAccumulateComponent, MMAcCfg, MMAcDims,
                                                                    MMAcWidths)
from spire.expr import Const, Register, SInt, cat, fit_width, mux, reinterpret

MODULE = "accel_core"
WORST_CYCLES = 888


def log2_exact(x: int, what: str) -> int:
    if x < 2 or x & (x - 1):
        raise ValueError(f"{what} = {x} must be a power of two and at least 2")
    return x.bit_length() - 1


@dataclass(frozen=True)
class AccelCfg:
    T: int = 8      # rows of X and Y (tokens)
    D: int = 8      # reduction dimension: columns of X, rows of W
    DP: int = 8     # D': columns of W and Y
    n: int = 4      # tile size: one channel word = n elements, the PE is n×n×n
    w: int = 4      # signed element width of X and W

    @property
    def w_acc(self) -> int:
        """Exact for signed operands: |Σ| ≤ D·2^(2w−2), which needs 2w + log2(D) bits."""
        return 2 * self.w + log2_exact(self.D, "D")

    # tile counts and counter widths
    @property
    def TI(self) -> int: return self.T // self.n
    @property
    def TL(self) -> int: return self.D // self.n
    @property
    def TJ(self) -> int: return self.DP // self.n

    # address widths, in tile-row words: X has T·D/n words, W has D·D'/n, Y has T·D'/n
    @property
    def ax(self) -> int: return log2_exact(self.T * self.D // self.n, "T·D/n")
    @property
    def aw(self) -> int: return log2_exact(self.D * self.DP // self.n, "D·D'/n")
    @property
    def ay(self) -> int: return log2_exact(self.T * self.DP // self.n, "T·D'/n")

    def check(self) -> "AccelCfg":
        for v, what in ((self.TI, "T/n"), (self.TL, "D/n"), (self.TJ, "D'/n"), (self.n, "n")):
            log2_exact(v, what)
        for v, what in ((self.T, "T"), (self.D, "D"), (self.DP, "D'")):
            if v % self.n:
                raise ValueError(f"{what} = {v} must be a multiple of n = {self.n}")
        return self


def io_record(cfg: AccelCfg) -> IORecord:
    """The frozen port list of SPEC.md. Every candidate must declare exactly these ports."""
    n, w, wa = cfg.n, cfg.w, cfg.w_acc
    return IORecord(
        rda_req=Output(UInt(1)), rda_addr=Output(UInt(cfg.ax)), rda_valid=Input(UInt(1)), rda_data=Input(UInt(n * w)),
        rdw_req=Output(UInt(1)), rdw_addr=Output(UInt(cfg.aw)), rdw_valid=Input(UInt(1)), rdw_data=Input(UInt(n * w)),
        wr_valid=Output(UInt(1)), wr_addr=Output(UInt(cfg.ay)), wr_data=Output(UInt(n * wa)),
        wr_ready=Input(UInt(1)),
        done=Output(UInt(1)),
    )


def tile_engine(cfg: AccelCfg) -> MatmulAccumulateComponent:
    """The PE: the library's combinational n×n×n MMAC, Y = A·B + C, signed two's complement (as in the paper's
    gate-class study). In the Design DB this is the PE slot; any admitted implementation can replace it."""
    enc = Encoding.twos_complement
    mmac = MMAcCfg(dims=MMAcDims(dim_m=cfg.n, dim_n=cfg.n, dim_k=cfg.n),
                   widths=MMAcWidths(a_width=cfg.w, b_width=cfg.w, c_width=cfg.w_acc),
                   mult_cfg=MultiplierConfig(use_operator=True, encodings=TwoInputAritEncodings.with_enc(enc)),
                   add_cfg=AdderConfig(use_operator=True, encoding=enc, full_output_bit=True))
    return MatmulAccumulateComponent(mmac, signed_io_type=True)


class AccelGolden(Component):
    def __init__(self, cfg: AccelCfg = AccelCfg()):
        self.cfg = cfg.check()
        self.io = io_record(cfg)
        self.elaborate()

    def elaborate(self):
        c, io = self.cfg, self.io
        n, wa = c.n, c.w_acc
        lg_n, lg_i, lg_l, lg_j = (log2_exact(v, s) for v, s in ((n, "n"), (c.TI, "T/n"), (c.TL, "D/n"), (c.TJ, "D'/n")))

        # ---- state ----
        S_ISSUE, S_WAIT, S_MAC, S_WRITE, S_DONE = (Const(v, UInt(3)) for v in range(5))
        state = Register(UInt(3), init=0, name="state")
        I = Register(UInt(lg_i), init=0, name="ti")          # output tile row
        J = Register(UInt(lg_j), init=0, name="tj")          # output tile column
        L = Register(UInt(lg_l), init=0, name="tl")          # reduction tile
        r = Register(UInt(lg_n), init=0, name="row")         # row within a tile
        got_a = Register(Bool(), init=0, name="got_a")       # this row's X response has arrived
        got_w = Register(Bool(), init=0, name="got_w")       # this row's W response has arrived
        a_buf = [Register(UInt(n * c.w), init=0, name=f"a_buf{k}") for k in range(n)]   # X tile, one word per row
        b_buf = [Register(UInt(n * c.w), init=0, name=f"b_buf{k}") for k in range(n)]   # W tile, one word per row
        acc = Register(UInt(n * n * wa), init=0, name="acc")                              # Y tile, packed row-major
        wrote = Register(Bool(), init=0, name="wrote")       # this round's Y word (previous tile) is written
        mc = Register(UInt(5), init=0, name="mc")            # MAC step 0..16: product index (acc row, reduction index)
        pi = Register(UInt(4), init=0, name="pi")            # index of the products held in pr
        pr = Register(UInt(32), init=0, name="pr")           # four registered products

        r_last = r == n - 1
        l_last = L == c.TL - 1
        j_last = J == c.TJ - 1
        i_last = I == c.TI - 1

        # ---- serial two-stage PE: stage 1 multiplies (index mc), stage 2 accumulates (index pi = mc - 1) ----
        a_sel = mc[2:4]
        k_sel = mc[0:2]

        def sel4(idx, items):
            out = items[3]
            for q in reversed(range(3)):
                out = mux(idx == q, items[q], out)
            return out

        def sel4o(idx, items, w_):
            out = None
            for q in range(4):
                t = mux(idx == q, items[q], Const(0, UInt(w_)))
                out = t if out is None else (out | t)
            return out

        row_words = [acc[k * n * wa:(k + 1) * n * wa] for k in range(n)]
        a_row = sel4o(a_sel, a_buf, 16)
        a_el = sel4(k_sel, [a_row[4 * q:4 * q + 4] for q in range(4)])
        b_row = sel4(k_sel, b_buf)
        pr_next = cat(*[reinterpret(fit_width(reinterpret(a_el, SInt(4)) * reinterpret(b_row[4 * j:4 * j + 4], SInt(4)),
                                              SInt(8)), UInt(8)) for j in range(4)])
        pa = pi[2:4]
        pk = pi[0:2]
        row_sel = mux(state == S_MAC, pa, r)
        acc_row = sel4o(row_sel, row_words, 44)
        first = (L == 0) & (pk == 0)
        new_els = []
        for j in range(4):
            old = mux(first, Const(0, UInt(wa)), acc_row[j * wa:(j + 1) * wa])
            p8 = pr[8 * j:8 * j + 8]
            lo = old[0:6] + p8[0:6]
            hx = cat(p8[6:8], p8[7:8], p8[7:8], p8[7:8])
            h0 = fit_width(old[6:11] + hx, UInt(5))
            h1 = fit_width(old[6:11] + hx + 1, UInt(5))
            new_els.append(cat(lo[0:6], mux(lo[6:7] == 1, h1, h0)))
        new_row = cat(*new_els)
        acc_next = cat(*[mux(pa == q, new_row, row_words[q]) for q in range(4)])

        # ---- outputs (Moore, from the state) ----
        in_issue = state == S_ISSUE
        in_write = state == S_WRITE
        io.rda_req <<= in_issue
        io.rdw_req <<= in_issue
        io.rda_addr <<= cat(L, r, I)                         # X row I*n+r, chunk L:  ((I*n + r)*(D/n) + L)
        io.rdw_addr <<= cat(J, r, L)                         # W row L*n+r, chunk J:  ((L*n + r)*(D'/n) + J)
        in_wait = state == S_WAIT
        io.wr_valid <<= in_write | (in_wait & (wrote == 0))
        io.wr_addr <<= mux(in_write, cat(J, r, I), cat(~J, r, I & J))   # WRITE: this tile; WAIT: the previous one
        wr_word = acc_row
        io.wr_data <<= wr_word
        io.done <<= state == S_DONE

        # ---- next state ----
        rda_valid = io.rda_valid == 1
        rdw_valid = io.rdw_valid == 1
        wr_done = io.wr_ready == 1
        a_now = got_a | rda_valid
        w_now = got_w | rdw_valid
        wr_now = wrote | wr_done
        with switch_(state):
            with case_(S_ISSUE):
                state <<= S_WAIT
                wrote <<= (L == 1) | ((I == 0) & (J == 0))
            with case_(S_WAIT):
                mc <<= 0
                with if_(rda_valid):                         # a response is captured in the cycle it is valid
                    got_a <<= 1
                    for k in range(n):
                        with if_(r == k):
                            a_buf[k] <<= io.rda_data
                with if_(rdw_valid):
                    got_w <<= 1
                    for k in range(n):
                        with if_(r == k):
                            b_buf[k] <<= io.rdw_data
                with if_(wr_done):
                    wrote <<= 1
                with if_(a_now & w_now & wr_now):            # both rows in and the word written: next row, or the multiply
                    got_a <<= 0
                    got_w <<= 0
                    with if_(r_last):
                        r <<= 0
                        state <<= S_MAC
                    with else_():
                        r <<= r + 1
                        state <<= S_ISSUE
            with case_(S_MAC):
                with if_(~(mc == 0)):
                    acc <<= acc_next
                pr <<= pr_next
                pi <<= mc[0:4]
                mc <<= mc + 1
                with if_(mc == 16):
                    with if_(l_last):
                        L <<= 0
                        with if_(i_last & j_last):
                            state <<= S_WRITE
                        with else_():
                            state <<= S_ISSUE
                            J <<= J + 1
                            with if_(j_last):
                                I <<= I + 1
                    with else_():
                        L <<= L + 1
                        state <<= S_ISSUE
            with case_(S_WRITE):
                with if_(wr_done):                           # the write is committed in this cycle
                    with if_(r_last):
                        r <<= 0
                        with if_(j_last):
                            J <<= 0
                            with if_(i_last):
                                state <<= S_DONE
                            with else_():
                                I <<= I + 1
                                state <<= S_ISSUE
                        with else_():
                            J <<= J + 1
                            state <<= S_ISSUE
                    with else_():
                        r <<= r + 1
            with default():
                state <<= S_DONE


def build(cfg: AccelCfg = AccelCfg()):
    """Netlist with the framework clock and (asynchronous, active-high) reset, as the slot registers it."""
    return AccelGolden(cfg).to_netlist(MODULE, with_clock=True, with_reset=True)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--T", type=int, default=8); ap.add_argument("--D", type=int, default=8)
    ap.add_argument("--DP", type=int, default=8); ap.add_argument("--n", type=int, default=4)
    ap.add_argument("--w", type=int, default=4); ap.add_argument("-o", "--out", default="design.v")
    a = ap.parse_args()
    cfg = AccelCfg(T=a.T, D=a.D, DP=a.DP, n=a.n, w=a.w)
    build(cfg).to_verilog_file(a.out)
    print(f"wrote {a.out}: {MODULE} T={cfg.T} D={cfg.D} D'={cfg.DP} n={cfg.n} w={cfg.w} w_acc={cfg.w_acc}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
