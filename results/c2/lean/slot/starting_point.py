"""Starting point of the C3 benchmark (register upsets): the plain `accel_core` design with every register twice.
Each register `x` has a copy `x_c`; both load the same next value (the wire `x_n`), so in a fault-free run they are
equal in every cycle. `err` is high while any register differs from its copy: in the cycle of any single upset,
whichever register or copy was hit. So a run never ends with a wrong `done`, and after an upset it ends at once. The
simplest safe C3 design, at about the cost of a second set of registers and one comparison per bit; not a template.

Y = X · W behind two tile-row read channels and one tile-row write channel (interface: description.md).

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

usage: starting_point.py [--T 8 --D 8 --DP 8 --n 4 --w 4] [-o design.v]      (module name: accel_core)
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import reduce

from spire import Bool, Component, IORecord, Input, Output, UInt, Wire
from spire.arithmetic.int_arithmetic_config import AdderConfig, MultiplierConfig
from spire.arithmetic.int_multipliers.eval.multiplier_stage_options_demo_lib import TwoInputAritEncodings
from spire.arithmetic.int_multipliers.eval.testvector_generation import Encoding
from spire.composite.array import Array
from spire.control_structures import case_, default, else_, if_, switch_
from spire.cores.matmul_accumulate.matmul_accumulate_core import (MatmulAccumulateComponent, MMAcCfg, MMAcDims,
                                                                    MMAcWidths)
from spire.expr import Const, Register, SInt, cat, fit_width, mux

MODULE = "accel_core"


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
    """The frozen port list of description.md. Every candidate must declare exactly these ports."""
    n, w, wa = cfg.n, cfg.w, cfg.w_acc
    return IORecord(
        rda_req=Output(UInt(1)), rda_addr=Output(UInt(cfg.ax)), rda_valid=Input(UInt(1)), rda_data=Input(UInt(n * w)),
        rdw_req=Output(UInt(1)), rdw_addr=Output(UInt(cfg.aw)), rdw_valid=Input(UInt(1)), rdw_data=Input(UInt(n * w)),
        wr_valid=Output(UInt(1)), wr_addr=Output(UInt(cfg.ay)), wr_data=Output(UInt(n * wa)),
        wr_ready=Input(UInt(1)),
        done=Output(UInt(1)),
        err=Output(UInt(1)),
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
        pairs = []                                           # (register, its copy)

        def reg(typ, name):
            """A register, twice: `name` and `name_c` both load the wire `name_n` (returned; default: hold)."""
            x, x_c = Register(typ, init=0, name=name), Register(typ, init=0, name=f"{name}_c")
            x_n = Wire(typ, name=f"{name}_n")
            x_n <<= x
            x <<= x_n
            x_c <<= x_n
            pairs.append((x, x_c))
            return x, x_n

        state, state_n = reg(UInt(3), "state")
        I, I_n = reg(UInt(lg_i), "ti")                       # output tile row
        J, J_n = reg(UInt(lg_j), "tj")                       # output tile column
        L, L_n = reg(UInt(lg_l), "tl")                       # reduction tile
        r, r_n = reg(UInt(lg_n), "row")                      # row within a tile
        got_a, got_a_n = reg(Bool(), "got_a")                # this row's X response has arrived
        got_w, got_w_n = reg(Bool(), "got_w")                # this row's W response has arrived
        a_buf, a_buf_n = map(list, zip(*[reg(UInt(n * c.w), f"a_buf{k}") for k in range(n)]))   # X tile, a word per row
        b_buf, b_buf_n = map(list, zip(*[reg(UInt(n * c.w), f"b_buf{k}") for k in range(n)]))   # W tile, a word per row
        acc, acc_n = reg(UInt(n * n * wa), "acc")                                         # Y tile, packed row-major

        r_last = r == n - 1
        l_last = L == c.TL - 1
        j_last = J == c.TJ - 1
        i_last = I == c.TI - 1

        # ---- PE: acc_next = A_buf · B_buf + (L == 0 ? 0 : acc) ----
        pe = tile_engine(c)
        pe.io.A <<= cat(*a_buf)                              # row 0 in the low bits, element 0 in the low bits
        pe.io.B <<= cat(*b_buf)
        pe.io.C <<= mux(L == 0, Const(0, UInt(n * n * wa)), acc)
        y_word = Array([Array([fit_width(pe.io.Y[i, j], SInt(wa)) for j in range(n)]) for i in range(n)]).to_bits()

        # ---- outputs (Moore, from the state) ----
        in_issue = state == S_ISSUE
        in_write = state == S_WRITE
        io.rda_req <<= in_issue
        io.rdw_req <<= in_issue
        io.rda_addr <<= cat(L, r, I)                         # X row I*n+r, chunk L:  ((I*n + r)*(D/n) + L)
        io.rdw_addr <<= cat(J, r, L)                         # W row L*n+r, chunk J:  ((L*n + r)*(D'/n) + J)
        io.wr_valid <<= in_write
        io.wr_addr <<= cat(J, r, I)                          # Y row I*n+r, chunk J:  ((I*n + r)*(D'/n) + J)
        row_words = [acc[k * n * wa:(k + 1) * n * wa] for k in range(n)]
        wr_word = row_words[n - 1]
        for k in reversed(range(n - 1)):
            wr_word = mux(r == k, row_words[k], wr_word)
        io.wr_data <<= wr_word
        io.done <<= state == S_DONE
        io.err <<= reduce(lambda a, b: a | b, [x != x_c for x, x_c in pairs])   # a register and its copy differ

        # ---- next state (the wires both copies load) ----
        rda_valid = io.rda_valid == 1
        rdw_valid = io.rdw_valid == 1
        wr_done = io.wr_ready == 1
        a_now = got_a | rda_valid
        w_now = got_w | rdw_valid
        with switch_(state):
            with case_(S_ISSUE):
                state_n <<= S_WAIT
            with case_(S_WAIT):
                with if_(rda_valid):                         # a response is captured in the cycle it is valid
                    got_a_n <<= 1
                    for k in range(n):
                        with if_(r == k):
                            a_buf_n[k] <<= io.rda_data
                with if_(rdw_valid):
                    got_w_n <<= 1
                    for k in range(n):
                        with if_(r == k):
                            b_buf_n[k] <<= io.rdw_data
                with if_(a_now & w_now):                     # both rows in: next row, or the multiply
                    got_a_n <<= 0
                    got_w_n <<= 0
                    with if_(r_last):
                        r_n <<= 0
                        state_n <<= S_MAC
                    with else_():
                        r_n <<= r + 1
                        state_n <<= S_ISSUE
            with case_(S_MAC):
                acc_n <<= y_word
                with if_(l_last):
                    L_n <<= 0
                    state_n <<= S_WRITE
                with else_():
                    L_n <<= L + 1
                    state_n <<= S_ISSUE
            with case_(S_WRITE):
                with if_(wr_done):                           # the write is committed in this cycle
                    with if_(r_last):
                        r_n <<= 0
                        with if_(j_last):
                            J_n <<= 0
                            with if_(i_last):
                                state_n <<= S_DONE
                            with else_():
                                I_n <<= I + 1
                                state_n <<= S_ISSUE
                        with else_():
                            J_n <<= J + 1
                            state_n <<= S_ISSUE
                    with else_():
                        r_n <<= r + 1
            with default():
                state_n <<= S_DONE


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
