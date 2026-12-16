"""accel_core, contract C3 (register upsets): pipelined serial row engine around a rotating W store.

Y = X · W, T = D = D' = 8, n = 4, w = 4.

Structure (not the starting point's tile engine):
  * W is read once (16 words) into a 16-word ring (shift register with enable). Ring order = MAC order
    (chunk 0: l = 0..7, chunk 1: l = 0..7), so the multipliers always read the head word; no read mux.
  * X is streamed row by row through three word slots (xa, xb: the current row, a ring of 8 elements that
    rotates with the W ring, so the multipliers always read element 0 of xa; xp: prefetch).
  * 4 signed 4x4 multipliers -> product registers -> 4 accumulators: one Y word (4 elements) per 8 MAC steps;
    the finished word moves to an output register that offers the write, so the next word is computed while the
    write waits for wr_ready.
  * One outstanding request per read channel, re-issued in the cycle of the response (a request is outstanding
    in every cycle, so the memory system's per-channel guarantee gives one word per window).

Upsets. `err` is a register: it loads the OR of all checks, so an upset in cycle t is reported in cycle t+1 at
the latest for registers checked in every cycle:
  * control registers (parity per group, the parity bit loads the parity of the group's next value),
  * product registers and accumulators (each twice, compared),
  * the output word (parity per element, loaded from the accumulator's parity),
  * the two flags of `done` (done = both; a difference raises err in the same cycle), so a single upset can
    neither raise `done` nor delay the end of the run beyond the cycle in which `done` would have risen.
  Data that only waits carries its parity with it and is checked where it is used: a W ring word at the head of
  the ring, an X element at the head of the row. The check fires in the cycle of the use, `err` is high in the
  next one, long before the product could reach the Y memory and `done`.
  In the one cycle between upset and err: `done` cannot rise (two flags), and at most one extra request per channel
  can be issued (one request port, normally at most one outstanding), so at most 2 are outstanding; requests are
  gated by err. Timing never depends on data registers, so the run under an upset ends no later than fault-free.
"""
from __future__ import annotations

from spire import Component, IORecord, Input, Output, UInt, Wire
from spire.expr import Const, Register, SInt, cat, fit_width, mux, reinterpret
from spire.reduce import reduce_tree

MODULE = "accel_core"
N, W_EL, WA = 4, 4, 11          # tile size, element width, accumulator width
PROD_DUP = False                 # product registers: duplicate (True) or parity (False)
ACC_DUP = True                  # accumulators: duplicate (True) or parity per element (False)
CTRL_DUP = False                # control registers: duplicate (True) or parity per group (False)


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
        checks = []                      # 1-bit expressions: a check failed

        def reg(width, name):
            r = Register(UInt(width), init=0, name=name)
            d = Wire(UInt(width), name=f"{name}_d")
            r <<= d
            return r, d

        def dup(r, d, name):
            """A second copy of register r (loading the same d), compared in every cycle."""
            c = Register(UInt(r.typ.width), init=0, name=f"{name}_c")
            c <<= d
            checks.append(r != c)

        def ctrl_group(name, regs_d):
            """One parity bit over a group of registers, checked in every cycle (or: every register twice)."""
            if CTRL_DUP:
                for k, (r, d) in enumerate(regs_d):
                    dup(r, d, f"{name}{k}")
                return
            p, p_d = reg(1, f"p_{name}")
            p_d <<= xor_all([par(d) for _, d in regs_d])
            checks.append(xor_all([par(r) for r, _ in regs_d] + [p]))

        rda_valid, rdw_valid, wr_ready = io.rda_valid, io.rdw_valid, io.wr_ready
        errf, errf_d = reg(1, "errf")

        # ------------------------------------------------------------------ control registers
        wk, wk_d = reg(5, "wk")              # W requests issued (0..16)
        wpend, wpend_d = reg(1, "wpend")     # a W request is outstanding
        xk, xk_d = reg(5, "xk")              # X requests issued (0..16)
        xpend, xpend_d = reg(1, "xpend")     # an X request is outstanding
        cnt, cnt_d = reg(2, "cnt")           # X words held (xa, xb, xp in this order)
        s, s_d = reg(4, "s")                 # MAC step: s[3] = chunk, s[2:0] = l
        pv, pv_d = reg(1, "pv")              # the product registers hold a product to accumulate
        accf, accf_d = reg(1, "accf")        # the accumulators hold a finished word
        outf, outf_d = reg(1, "outf")        # the output register offers a word
        yk, yk_d = reg(4, "yk")              # Y words committed (mod 16) = address of the offered word
        d1, d1_d = reg(1, "d1")              # done, twice
        d2 = Register(UInt(1), init=0, name="d2")
        d2 <<= d1_d

        l_zero = (s[0:3] == 0)
        l_last = (s[0:3] == 7)
        fin = pv & l_zero                    # the product in the pipe is the last of its word
        w_loaded = wk[4] & ~wpend
        mac_go = w_loaded & cnt[1] & ~accf & ~fin
        pop = mac_go & l_last & s[3]
        commit = outf & wr_ready
        xfer = accf & (~outf | wr_ready)

        # W requests: one outstanding, re-issued in the cycle of the response
        wreq = ~wk[4] & (~wpend | rdw_valid) & ~errf
        wk_d <<= mux(wreq, (wk + 1)[0:5], wk)
        wpend_d <<= wreq | (wpend & ~rdw_valid)
        io.rdw_req <<= wreq
        io.rdw_addr <<= cat(wk[3], wk[0:3])          # ring order: chunk in bit 3 of the index -> word l*2 + c

        # X requests: one outstanding, only while a slot is free for the response
        cnt3 = cnt[0] & cnt[1]
        room = pop | ~(cnt[1] & (cnt[0] | rda_valid))
        xreq = ~xk[4] & (~xpend | rda_valid) & room & ~errf
        xk_d <<= mux(xreq, (xk + 1)[0:5], xk)
        xpend_d <<= xreq | (xpend & ~rda_valid)
        io.rda_req <<= xreq
        io.rda_addr <<= xk[0:4]
        cnt_d <<= mux(pop, cat(cnt[0] | rda_valid, Const(0, UInt(1))), (cnt + rda_valid)[0:2])

        s_d <<= mux(mac_go, (s + 1)[0:4], s)
        pv_d <<= mac_go
        accf_d <<= fin | (accf & ~xfer)
        outf_d <<= xfer | (outf & ~wr_ready)
        yk_d <<= mux(commit, (yk + 1)[0:4], yk)
        d1_d <<= d1 | (commit & (yk == 15))

        ctrl_group("cw", [(wk, wk_d), (wpend, wpend_d)])
        ctrl_group("cx", [(xk, xk_d), (xpend, xpend_d), (cnt, cnt_d)])
        ctrl_group("cm", [(s, s_d), (pv, pv_d), (accf, accf_d), (outf, outf_d), (yk, yk_d)])

        # ------------------------------------------------------------------ W ring
        NWORDS = 16
        ring = [reg(16, f"w{i}") for i in range(NWORDS)]
        rpar = [reg(1, f"pw{i}") for i in range(NWORDS)]
        wshift = rdw_valid | mac_go
        pin_w = par(io.rdw_data)
        for i in range(NWORDS):
            r, d = ring[i]
            p, p_d = rpar[i]
            if i < NWORDS - 1:
                nxt, pnxt = ring[i + 1][0], rpar[i + 1][0]
            else:
                nxt, pnxt = mux(rdw_valid, io.rdw_data, ring[0][0]), mux(rdw_valid, pin_w, rpar[0][0])
            d <<= mux(wshift, nxt, r)
            p_d <<= mux(wshift, pnxt, p)
        w_head = ring[0][0]
        checks.append(par(w_head) ^ rpar[0][0])

        # ------------------------------------------------------------------ X slots (parity per element)
        xa, xa_d = reg(16, "xa"); pxa, pxa_d = reg(4, "pxa")
        xb, xb_d = reg(16, "xb"); pxb, pxb_d = reg(4, "pxb")
        xp, xp_d = reg(16, "xp"); pxp, pxp_d = reg(4, "pxp")
        pin_x = cat(*[par(io.rda_data[4 * k:4 * k + 4]) for k in range(4)])
        xa_en = pop | (rda_valid & ~cnt[0] & ~cnt[1])
        xb_en = rda_valid & cnt[0]
        xp_en = rda_valid & cnt[1]
        rot_a, rot_b = cat(xa[4:16], xb[0:4]), cat(xb[4:16], xa[0:4])        # the row, rotated by one element
        prot_a, prot_b = cat(pxa[1:4], pxb[0]), cat(pxb[1:4], pxa[0])
        xa_d <<= mux(xa_en, mux(cnt3, xp, io.rda_data), mux(mac_go, rot_a, xa))
        pxa_d <<= mux(xa_en, mux(cnt3, pxp, pin_x), mux(mac_go, prot_a, pxa))
        xb_d <<= mux(xb_en, io.rda_data, mux(mac_go, rot_b, xb))
        pxb_d <<= mux(xb_en, pin_x, mux(mac_go, prot_b, pxb))
        xp_d <<= mux(xp_en, io.rda_data, xp)
        pxp_d <<= mux(xp_en, pin_x, pxp)
        checks.append(par(xa[0:4]) ^ pxa[0])

        # ------------------------------------------------------------------ MAC
        xs = reinterpret(xa[0:4], SInt(W_EL))
        outs = []
        for j in range(N):
            wj = reinterpret(w_head[j * W_EL:(j + 1) * W_EL], SInt(W_EL))
            # product register: loads in every cycle; pv says whether it is accumulated
            pr, pr_d = reg(2 * W_EL, f"prod{j}")
            pr_d <<= reinterpret(xs * wj, UInt(2 * W_EL))
            if PROD_DUP:
                dup(pr, pr_d, f"prod{j}")
            else:
                pp, pp_d = reg(1, f"pprod{j}")
                pp_d <<= par(pr_d)
                checks.append(par(pr) ^ pp)
            # accumulator: cleared when the word moves to the output register
            a, a_d = reg(WA, f"acc{j}")
            total = Wire(UInt(WA), name=f"sum{j}")
            total <<= (a + reinterpret(fit_width(reinterpret(pr, SInt(2 * W_EL)), SInt(WA)), UInt(WA)))[0:WA]
            a_d <<= mux(pv, total, mux(xfer, Const(0, UInt(WA)), a))
            if ACC_DUP:
                dup(a, a_d, f"acc{j}")
            else:
                pa, pa_d = reg(1, f"pacc{j}")
                pa_d <<= par(a_d)
                checks.append(par(a) ^ pa)
            # output register: parity from the accumulator's value
            o, o_d = reg(WA, f"out{j}")
            po, po_d = reg(1, f"pout{j}")
            o_d <<= mux(xfer, a, o)
            po_d <<= mux(xfer, par(a), po)
            checks.append(par(o) ^ po)
            outs.append(o)

        errf_d <<= or_all(checks) | errf
        io.wr_valid <<= outf
        io.wr_addr <<= yk
        io.wr_data <<= cat(*outs)
        io.done <<= d1 & d2
        io.err <<= errf | (d1 ^ d2)          # the done flags differ: reported at once


def build():
    return Accel().to_netlist(MODULE, with_clock=True, with_reset=True)


if __name__ == "__main__":
    build().to_verilog_file("design.v")
