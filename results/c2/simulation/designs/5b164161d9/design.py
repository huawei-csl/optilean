"""accel_core, contract C3 (register upsets): serial row engine around a rotating W store.

Y = X · W, T = D = D' = 8, n = 4, w = 4.

Structure (not the starting point's tile engine):
  * W is read once (16 words) into a 16-word ring (shift register with enable). Ring order = MAC order
    (chunk 0: l = 0..7, chunk 1: l = 0..7), so the multipliers always read the head word; no read mux.
  * X is streamed row by row through three word slots (xa, xb: the current row, xp: prefetch).
  * 4 signed 4x4 multipliers + 4 accumulators: one Y word (4 elements) in 8 MAC cycles; the finished word moves to
    an output register that offers the write, so the next word is computed while the write waits for wr_ready.
  * One outstanding request per read channel, re-issued in the cycle of the response (a request is outstanding
    in every cycle, so the memory system's per-channel guarantee gives one word per window).

Upsets: every register is covered by a parity bit that is checked before the register's value is used:
  * control registers, the current X row, the accumulators and the output word: checked in every cycle
    (err in the cycle of the upset);
  * W ring words and the X prefetch word carry their parity bit with them and are checked when they reach
    the head / the current row, i.e. in the cycle in which they would first be used. An upset in a word that is
    never used again does no harm.
  A parity bit loads the parity of the value its register loads (for data that only moves: the moved parity bit),
  so in a fault-free run no check ever fires. Timing never depends on data registers, so the run length under an
  upset is the fault-free one or shorter.
"""
from __future__ import annotations

from spire import Component, IORecord, Input, Output, UInt, Wire
from spire.expr import Const, Register, SInt, cat, fit_width, mux, reinterpret
from spire.reduce import reduce_tree

MODULE = "accel_core"
N, W_EL, WA = 4, 4, 11          # tile size, element width, accumulator width
ACC_DUP = False                 # accumulators: duplicate (True) or parity per element (False)


def xor_all(bits):
    return reduce_tree(lambda a, b: a ^ b, list(bits))


def or_all(bits):
    return reduce_tree(lambda a, b: a | b, list(bits))


def par(e):
    """Parity of all bits of an expression."""
    w = e.typ.width
    if w == 1:
        return e
    return xor_all([e[i] for i in range(w)])


class Accel(Component):
    def __init__(self):
        self.io = IORecord(
            rda_req=Output(UInt(1)), rda_addr=Output(UInt(4)), rda_valid=Input(UInt(1)), rda_data=Input(UInt(16)),
            rdw_req=Output(UInt(1)), rdw_addr=Output(UInt(4)), rdw_valid=Input(UInt(1)), rdw_data=Input(UInt(16)),
            wr_valid=Output(UInt(1)), wr_addr=Output(UInt(4)), wr_data=Output(UInt(44)),
            wr_ready=Input(UInt(1)), done=Output(UInt(1)), err=Output(UInt(1)),
        )
        self.elaborate()

    def elaborate(self):
        io = self.io
        checks = []                      # 1-bit expressions: a parity check failed

        def reg(width, name):
            r = Register(UInt(width), init=0, name=name)
            d = Wire(UInt(width), name=f"{name}_d")
            r <<= d
            return r, d

        def ctrl_group(name, regs_d):
            """One parity bit over a group of registers, checked in every cycle."""
            p, p_d = reg(1, f"p_{name}")
            p_d <<= xor_all([par(d) for _, d in regs_d])
            checks.append(xor_all([par(r) for r, _ in regs_d] + [p]))

        rda_valid, rdw_valid, wr_ready = io.rda_valid, io.rdw_valid, io.wr_ready

        # ------------------------------------------------------------------ control registers
        wk, wk_d = reg(5, "wk")              # W requests issued (0..16)
        wpend, wpend_d = reg(1, "wpend")     # a W request is outstanding
        xk, xk_d = reg(5, "xk")              # X requests issued (0..16)
        xpend, xpend_d = reg(1, "xpend")     # an X request is outstanding
        cnt, cnt_d = reg(2, "cnt")           # X words held (xa, xb, xp in this order)
        s, s_d = reg(4, "s")                 # MAC step: s[3] = chunk, s[2:0] = l
        accf, accf_d = reg(1, "accf")        # the accumulators hold a finished word
        outf, outf_d = reg(1, "outf")        # the output register offers a word
        yk, yk_d = reg(5, "yk")              # Y words committed (0..16)

        w_loaded = wk[4] & ~wpend
        mac_go = w_loaded & cnt[1] & ~accf
        l_first = (s[0:3] == 0)
        l_last = (s[0:3] == 7)
        pop = mac_go & l_last & s[3]
        commit = outf & wr_ready
        xfer = accf & (~outf | wr_ready)

        # W requests: one outstanding, re-issued in the cycle of the response
        wreq = ~wk[4] & (~wpend | rdw_valid)
        wk_d <<= mux(wreq, (wk + 1)[0:5], wk)
        wpend_d <<= wreq | (wpend & ~rdw_valid)
        io.rdw_req <<= wreq
        io.rdw_addr <<= cat(wk[3], wk[0:3])          # ring order: chunk in bit 3 of the index -> word l*2 + c

        # X requests: one outstanding, only while a slot is free for the response
        cnt3 = cnt[0] & cnt[1]
        room = pop | ~(cnt[1] & (cnt[0] | rda_valid))
        xreq = ~xk[4] & (~xpend | rda_valid) & room
        xk_d <<= mux(xreq, (xk + 1)[0:5], xk)
        xpend_d <<= xreq | (xpend & ~rda_valid)
        io.rda_req <<= xreq
        io.rda_addr <<= xk[0:4]
        cnt_d <<= mux(pop, cat(cnt[0] | rda_valid, Const(0, UInt(1))), (cnt + rda_valid)[0:2])

        s_d <<= mux(mac_go, (s + 1)[0:4], s)
        accf_d <<= mux(mac_go, l_last, accf & ~xfer)
        outf_d <<= xfer | (outf & ~wr_ready)
        yk_d <<= mux(commit, (yk + 1)[0:5], yk)

        ctrl_group("cw", [(wk, wk_d), (wpend, wpend_d)])
        ctrl_group("cx", [(xk, xk_d), (xpend, xpend_d), (cnt, cnt_d)])
        ctrl_group("cm", [(s, s_d), (accf, accf_d), (outf, outf_d), (yk, yk_d)])

        # ------------------------------------------------------------------ W ring
        NWORDS = 16
        ring = [reg(16, f"w{i}") for i in range(NWORDS)]
        rpar = [reg(1, f"pw{i}") for i in range(NWORDS)]
        wshift = rdw_valid | mac_go
        pin_w = par(rdw_data := io.rdw_data)
        for i in range(NWORDS):
            r, d = ring[i]
            p, p_d = rpar[i]
            if i < NWORDS - 1:
                nxt, pnxt = ring[i + 1][0], rpar[i + 1][0]
            else:
                nxt, pnxt = mux(rdw_valid, rdw_data, ring[0][0]), mux(rdw_valid, pin_w, rpar[0][0])
            d <<= mux(wshift, nxt, r)
            p_d <<= mux(wshift, pnxt, p)
        w_head = ring[0][0]
        checks.append(par(w_head) ^ rpar[0][0])

        # ------------------------------------------------------------------ X slots
        xa, xa_d = reg(16, "xa"); pxa, pxa_d = reg(1, "pxa")
        xb, xb_d = reg(16, "xb"); pxb, pxb_d = reg(1, "pxb")
        xp, xp_d = reg(16, "xp"); pxp, pxp_d = reg(1, "pxp")
        pin_x = par(io.rda_data)
        xa_en = pop | (rda_valid & ~cnt[0] & ~cnt[1])
        xb_en = rda_valid & cnt[0]
        xp_en = rda_valid & cnt[1]
        xa_d <<= mux(xa_en, mux(cnt3, xp, io.rda_data), xa)
        pxa_d <<= mux(xa_en, mux(cnt3, pxp, pin_x), pxa)
        xb_d <<= mux(xb_en, io.rda_data, xb)
        pxb_d <<= mux(xb_en, pin_x, pxb)
        xp_d <<= mux(xp_en, io.rda_data, xp)
        pxp_d <<= mux(xp_en, pin_x, pxp)
        checks.append(par(xa) ^ pxa)
        checks.append(par(xb) ^ pxb)

        # ------------------------------------------------------------------ MAC
        xw = mux(s[2], xb, xa)
        xn = mux(s[1], mux(s[0], xw[12:16], xw[8:12]), mux(s[0], xw[4:8], xw[0:4]))
        xs = reinterpret(xn, SInt(W_EL))
        acc, out = [], []
        for j in range(N):
            a, a_d = reg(WA, f"acc{j}")
            o, o_d = reg(WA, f"out{j}")
            wj = reinterpret(w_head[j * W_EL:(j + 1) * W_EL], SInt(W_EL))
            prod = reinterpret(fit_width(xs * wj, SInt(WA)), UInt(WA))
            base = mux(l_first, Const(0, UInt(WA)), a)
            total = Wire(UInt(WA), name=f"sum{j}")
            total <<= (base + prod)[0:WA]
            a_d <<= mux(mac_go, total, a)
            o_d <<= mux(xfer, a, o)
            pa, pa_d = reg(1, f"pacc{j}")
            po, po_d = reg(1, f"pout{j}")
            pa_d <<= mux(mac_go, par(total), pa)
            po_d <<= mux(xfer, pa, po)
            checks.append(par(a) ^ pa)
            checks.append(par(o) ^ po)
            acc.append(a); out.append(o)

        io.wr_valid <<= outf
        io.wr_addr <<= yk[0:4]
        io.wr_data <<= cat(*out)
        io.done <<= yk[4]
        io.err <<= or_all(checks)


def build():
    return Accel().to_netlist(MODULE, with_clock=True, with_reset=True)


if __name__ == "__main__":
    build().to_verilog_file("design.v")
