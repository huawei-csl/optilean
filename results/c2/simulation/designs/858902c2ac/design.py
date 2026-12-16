"""accel_core, contract C3 (register upsets): pipelined serial engine, 2 multipliers, one rotating W byte ring.

Y = X · W, T = D = D' = 8, n = 4, w = 4.

Structure (not the starting point's tile engine):
  * W is read once (16 words, chunk 0 first) into one ring of 32 bytes (half words) in MAC order: for chunk c,
    the lo bytes of l = 0..7, then the hi bytes of l = 0..7. The ring is filled through three entry points while
    it shifts, and a MAC step rotates it by one byte, so the two multipliers always read the head byte (2 elements
    of W); no read mux. The two halves of a word are 8 positions apart; the word's parity bit (two rings of 8
    bits, one per chunk) is checked whenever one of its halves is at the head.
  * X is streamed row by row through four word slots (xa, xb: the current row, a ring of 8 elements that
    rotates with the W ring, so the multipliers always read element 0 of xa; xp, xq: the next row).
  * 2 signed 4x4 multipliers -> product registers -> 2 accumulators (A). One Y word = two halves of 8 MAC steps:
    after the first half A moves to B, after the second {B, A} moves to the output register, which offers the
    write; the next word is computed while the write waits for wr_ready (17 cycles of work per 20-cycle window).
  * One outstanding request per read channel, re-issued in the cycle of the response (a request is outstanding
    in every cycle, so the memory system's per-channel guarantee gives one word per window).

Upsets. `err` is a register: it loads the OR of all checks, so an upset in cycle t is reported in cycle t+1 at
the latest for registers checked in every cycle:
  * control registers (parity per group, the parity bit loads the parity of the group's next value),
  * product registers, accumulators A and B, the output word (parity per element; a moved value takes its parity
    bit with it, a computed value gets the parity of the computed value),
  * the two flags of `done` (done = both; they are compared), so a single upset cannot raise `done`.
  Data that only waits carries its parity with it and is checked where it is used: a W word at the head of the
  active ring, an X element at the head of the row. The check fires in the cycle of the use, `err` is high in the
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
W_EL, WA = 4, 11                # element width, accumulator width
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
        cnt, cnt_d = reg(3, "cnt")           # X words held, 0..4 (xa, xb, xp, xq in this order)
        s, s_d = reg(5, "s")                 # MAC step: s[4] = chunk, s[3] = half, s[2:0] = l
        pv, pv_d = reg(1, "pv")              # the product registers hold a product to accumulate
        accf, accf_d = reg(1, "accf")        # {B, A} hold a finished word
        outf, outf_d = reg(1, "outf")        # the output register offers a word
        yk, yk_d = reg(4, "yk")              # Y words committed (mod 16) = address of the offered word
        d1, d1_d = reg(1, "d1")              # done, twice
        d2 = Register(UInt(1), init=0, name="d2")
        d2 <<= d1_d

        l_zero = (s[0:3] == 0)
        l_last = (s[0:3] == 7)
        bnd = pv & l_zero                    # the product in the pipe is the last of its half
        half_end = bnd & s[3]                # ... of the first half: A moves to B
        word_end = bnd & ~s[3]               # ... of the second half: the word is finished
        w_loaded = wk[4] & ~wpend
        mac_go = w_loaded & (cnt[1] | cnt[2]) & ~accf & ~word_end
        pop = mac_go & l_last & s[3] & s[4]
        commit = outf & wr_ready
        xfer = accf & (~outf | wr_ready)

        # W requests, chunk 0 first: one outstanding, re-issued in the cycle of the response
        wreq = ~wk[4] & (~wpend | rdw_valid) & ~errf
        wk_d <<= mux(wreq, (wk + 1)[0:5], wk)
        wpend_d <<= wreq | (wpend & ~rdw_valid)
        io.rdw_req <<= wreq
        io.rdw_addr <<= cat(wk[3], wk[0:3])         # index k: chunk k[3], row k[2:0] -> word l*2 + c

        # X requests: one outstanding, only while a slot is free for the response
        cnt_ge3 = cnt[2] | (cnt[1] & cnt[0])
        room = pop | ~(cnt[2] | (cnt[1] & cnt[0] & rda_valid))
        xreq = ~xk[4] & (~xpend | rda_valid) & room & ~errf
        xk_d <<= mux(xreq, (xk + 1)[0:5], xk)
        xpend_d <<= xreq | (xpend & ~rda_valid)
        io.rda_req <<= xreq
        io.rda_addr <<= xk[0:4]
        cnt_d <<= mux(pop, ((cnt + rda_valid) - 2)[0:3], (cnt + rda_valid)[0:3])

        s_d <<= mux(mac_go, (s + 1)[0:5], s)
        pv_d <<= mac_go
        accf_d <<= word_end | (accf & ~xfer)
        outf_d <<= xfer | (outf & ~wr_ready)
        yk_d <<= mux(commit, (yk + 1)[0:4], yk)
        d1_d <<= d1 | (commit & (yk == 15))
        checks.append(d1 ^ d2)

        ctrl_group("cw", [(wk, wk_d), (wpend, wpend_d)])
        ctrl_group("cx", [(xk, xk_d), (xpend, xpend_d), (cnt, cnt_d)])
        ctrl_group("cm", [(s, s_d), (pv, pv_d), (accf, accf_d), (outf, outf_d), (yk, yk_d)])

        # ------------------------------------------------------------------ W ring: 32 bytes, 16 word-parity bits
        # the response that arrives while wk = k is word k-1 (load order: chunk 0: l = 0..7, chunk 1: l = 0..7)
        arr_c1 = wk[4] | (wk[3] & (wk[2] | wk[1] | wk[0]))
        load0 = rdw_valid & ~arr_c1
        load1 = rdw_valid & arr_c1
        wshift = rdw_valid | mac_go
        lo_in, hi_in = io.rdw_data[0:8], io.rdw_data[8:16]
        pin_w = par(io.rdw_data)
        by = [reg(8, f"w{i}") for i in range(32)]
        for i in range(32):
            r, d = by[i]
            nxt = by[(i + 1) % 32][0]
            if i == 15:
                nxt = mux(load0, lo_in, nxt)
            elif i == 23:
                nxt = mux(load0, hi_in, mux(load1, lo_in, nxt))
            elif i == 31:
                nxt = mux(load1, hi_in, nxt)
            d <<= mux(wshift, nxt, r)
        # word parity: one ring of 8 bits per chunk, rotating while its chunk is loaded or used
        pheads = []
        for c in range(2):
            load = load0 if c == 0 else load1
            sh = load | ((mac_go & ~s[4]) if c == 0 else (mac_go & s[4]))
            pw = [reg(1, f"pw{c}_{i}") for i in range(8)]
            for i in range(8):
                p, p_d = pw[i]
                nxt = pw[i + 1][0] if i < 7 else mux(load, pin_w, pw[0][0])
                p_d <<= mux(sh, nxt, p)
            pheads.append(pw[0][0])
        w_head = by[0][0]                                 # the two W elements of this step
        w_mate = mux(s[3], by[24][0], by[8][0])           # the other half of the same word
        w_par = mux(s[4], pheads[1], pheads[0])
        checks.append(w_loaded & (par(w_head) ^ par(w_mate) ^ w_par))   # while loading, bytes are in transit

        # ------------------------------------------------------------------ X slots (parity per element)
        xa, xa_d = reg(16, "xa"); pxa, pxa_d = reg(4, "pxa")
        xb, xb_d = reg(16, "xb"); pxb, pxb_d = reg(4, "pxb")
        xp, xp_d = reg(16, "xp"); pxp, pxp_d = reg(4, "pxp")
        xq, xq_d = reg(16, "xq"); pxq, pxq_d = reg(4, "pxq")
        pin_x = cat(*[par(io.rda_data[4 * k:4 * k + 4]) for k in range(4)])
        # a response goes to slot number cnt (after a pop: cnt - 2); with a response cnt <= 3
        xa_en = pop | (rda_valid & ~cnt[0] & ~cnt[1])
        xb_en = pop | (rda_valid & cnt[0] & ~cnt[1])
        xp_en = rda_valid & cnt[1] & ~cnt[0]
        xq_en = rda_valid & cnt[1] & cnt[0]
        rot_a, rot_b = cat(xa[4:16], xb[0:4]), cat(xb[4:16], xa[0:4])        # the row, rotated by one element
        prot_a, prot_b = cat(pxa[1:4], pxb[0]), cat(pxb[1:4], pxa[0])
        xa_d <<= mux(xa_en, mux(cnt_ge3, xp, io.rda_data), mux(mac_go, rot_a, xa))
        pxa_d <<= mux(xa_en, mux(cnt_ge3, pxp, pin_x), mux(mac_go, prot_a, pxa))
        xb_d <<= mux(xb_en, mux(cnt[2], xq, io.rda_data), mux(mac_go, rot_b, xb))
        pxb_d <<= mux(xb_en, mux(cnt[2], pxq, pin_x), mux(mac_go, prot_b, pxb))
        xp_d <<= mux(xp_en, io.rda_data, xp)
        pxp_d <<= mux(xp_en, pin_x, pxp)
        xq_d <<= mux(xq_en, io.rda_data, xq)
        pxq_d <<= mux(xq_en, pin_x, pxq)
        checks.append(par(xa[0:4]) ^ pxa[0])

        # ------------------------------------------------------------------ MAC: 2 elements per step
        xs = reinterpret(xa[0:4], SInt(W_EL))
        lo, hi = [], []
        zero = Const(0, UInt(WA))
        for j in range(2):
            wj = reinterpret(w_head[j * W_EL:(j + 1) * W_EL], SInt(W_EL))
            # product register: loads in every cycle; pv says whether it is accumulated
            pr, pr_d = reg(2 * W_EL, f"prod{j}")
            pp, pp_d = reg(1, f"pprod{j}")
            pr_d <<= reinterpret(xs * wj, UInt(2 * W_EL))
            pp_d <<= par(pr_d)
            checks.append(par(pr) ^ pp)
            # accumulator A (cleared when its value moves on), hold register B (first half of the word)
            a, a_d = reg(WA, f"acca{j}"); pa, pa_d = reg(1, f"pacca{j}")
            b, b_d = reg(WA, f"accb{j}"); pb, pb_d = reg(1, f"paccb{j}")
            total = Wire(UInt(WA), name=f"sum{j}")
            total <<= (a + reinterpret(fit_width(reinterpret(pr, SInt(2 * W_EL)), SInt(WA)), UInt(WA)))[0:WA]
            ptotal = par(total)
            a_d <<= mux(pv, mux(half_end, zero, total), mux(xfer, zero, a))
            pa_d <<= mux(pv, ptotal & ~half_end, pa & ~xfer)
            b_d <<= mux(half_end, total, b)
            pb_d <<= mux(half_end, ptotal, pb)
            checks.append(par(a) ^ pa)
            checks.append(par(b) ^ pb)
            # output register: the parity bits move with the values
            for src, psrc, lst, nm in ((b, pb, lo, "lo"), (a, pa, hi, "hi")):
                o, o_d = reg(WA, f"out{nm}{j}")
                po, po_d = reg(1, f"pout{nm}{j}")
                o_d <<= mux(xfer, src, o)
                po_d <<= mux(xfer, psrc, po)
                checks.append(par(o) ^ po)
                lst.append(o)

        errf_d <<= or_all(checks) | errf
        io.wr_valid <<= outf
        io.wr_addr <<= yk
        io.wr_data <<= cat(*lo, *hi)
        io.done <<= d1 & d2
        io.err <<= errf


def build():
    return Accel().to_netlist(MODULE, with_clock=True, with_reset=True)


if __name__ == "__main__":
    build().to_verilog_file("design.v")
