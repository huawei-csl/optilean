"""accel_core, contract C3 (register upsets): pipelined serial engine, 2 multipliers, one rotating W byte ring.

Y = X · W, T = D = D' = 8, n = 4, w = 4.

Structure (not the starting point's tile engine):
  * W is read once (16 words, chunk 0 first) into one ring of 32 bytes (half words) in MAC order: for chunk c,
    the lo bytes of l = 0..7, then the hi bytes of l = 0..7. The ring is filled through three entry points while
    it shifts, and a MAC step rotates it by one byte, so the two multipliers always read the head byte (2 elements
    of W); no read mux. One X row = 32 MAC steps = one full rotation.
  * X is streamed row by row through four word slots (xa, xb: the current row, a ring of 8 elements that
    rotates with the W ring, so the multipliers always read element 0 of xa; xp, xq: the next row).
  * 2 signed 4x4 multipliers -> product registers -> 2 accumulators (A). One Y word = two halves of 8 MAC steps:
    after the first half A moves to B, after the second {B, A} moves to the output register, which offers the
    write; the next word is computed while the write waits for wr_ready (17 cycles of work per 20-cycle window).
  * One outstanding request per read channel, re-issued in the cycle of the response (a request is outstanding
    in every cycle, so the memory system's per-channel guarantee gives one word per window).
  * mac_go (a MAC step in this cycle) is a register that loads its own next value.

Upsets. `err` is the OR of a few error-flag registers (each loads the OR of a group of checks) and of the
comparison of the two `done` flags.
  Checked in every cycle (an upset in cycle t is reported in cycle t+1):
  * control registers (parity; the parity bit loads the parity of the next values, predicted with the late
    select last: par(mux(e, a, b)) = mux(e, par(a), par(b))),
  * product registers, accumulator A, the output word (parity; a moved value takes its parity bit with it,
    a computed value gets the parity of the computed value, predicted next to the carry-select structure).
    The hold register B (first half of a word) only waits: it is not checked itself, its parity bits move with
    it into the output register, whose check fires in the first cycle the word is offered; err is then high
    one cycle later, which is the earliest cycle in which `done` could rise after that write,
  * the two flags of `done` (done = both). A difference raises err in the same cycle, so a single upset can
    neither raise `done` nor delay the end of the run past the cycle in which `done` would have risen.
  Checked per rotation (stored operands; an upset is reported at the end of the rotation that used the value):
  * the W ring: one parity bit over all W bits read (wsum) against the running parity of the bytes the
    multipliers actually used in this rotation (wrun), compared at the last MAC step of every X row;
  * the X row: one parity bit per X word (it moves with the word; the parity of the row does not change when the
    row rotates) against the running parity of the elements used in this pass over the row (xrun), compared at
    the last step of every pass (8 MAC steps).
  An upset in a stored operand before its use makes that comparison fail; after its last use it does no harm. A
  wrong Y word may be written before the comparison, but the last comparison is at the last MAC step, at least
  three cycles before the last write and `done`, so such a run ends with `err`. An upset in wsum, wrun, xrun or a
  word parity bit can only raise `err`.
  In the one cycle between upset and err: `done` cannot rise (two flags), and at most one extra request per channel
  can be issued (one request port, normally at most one outstanding), so at most 2 are outstanding; requests are
  gated by the first error flag. Timing never depends on data registers, so a run with an upset ends no later than
  the fault-free run.
"""
from __future__ import annotations

from spire import Component, IORecord, Input, Output, UInt, Wire
from spire.expr import Const, Register, SInt, cat, fit_width, mux, reinterpret
from spire.reduce import reduce_tree

MODULE = "accel_core"
W_EL, WA = 4, 11                # element width, accumulator width
# structure options of this design (fixed; the generator explored them)
_F = "ROOM_POP=0,PRED=1,ERRW=1,OUT1=0,ONE_CTRL=1,NGRP=1,SHUF=1346,MULF=3,ADDF=2,PROD_DUP=0,GOR=1,CSUM=1,NOB=1"
def _flag(name, default):
    for kv in _F.split(","):
        if kv.startswith(name + "="):
            return int(kv.split("=")[1])
    return default
GATE_REQ = True
ROOM_POP = _flag("ROOM_POP", 1)
PRED = _flag("PRED", 0)           # control parity predicted with the late select last
ERRW = _flag("ERRW", 0)           # the W ring check has its own err flag
ACC_PAIR = _flag("ACC_PAIR", 0)   # one parity bit per accumulator pair instead of per element
OUT1 = _flag("OUT1", 0)           # one parity bit for the output word
PROD_PAIR = _flag("PROD_PAIR", 0) # one parity bit for both product registers
ONE_CTRL = _flag("ONE_CTRL", 0)
NGRP = _flag("NGRP", 1)           # err flags (groups of checks)
SHUF = _flag("SHUF", 0)           # order of the checks in the OR tree
MULF = _flag("MULF", 0)           # multiplier: 0 operator, 1 shift-add tree over w bits, 2 over x bits
ADDF = _flag("ADDF", 0)           # accumulator adder: 0 operator, 1 low 8 bits + selected high 3 bits,
                                  # 2: as 1, and the parity of the sum predicted with the late carry last
PROD_DUP = _flag("PROD_DUP", 0)   # product registers twice instead of parity
ACC_DUP = _flag("ACC_DUP", 0)     # accumulators A and B twice instead of parity
GOR = _flag("GOR", 0)             # mac_go from a register that loads its next value
CSUM = _flag("CSUM", 0)           # W ring and X row: one parity over the whole ring / row, checked per rotation
NOB = _flag("NOB", 0)             # the hold register B is checked when its value is in the output register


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


def smul(x, w):
    """Signed 4x4 product as 8 bits (two's complement): (product, its parity or None)."""
    if MULF == 0:
        return reinterpret(reinterpret(x, SInt(4)) * reinterpret(w, SInt(4)), UInt(8)), None
    a, b = (x, w) if MULF == 1 else (w, x)          # a: multiplicand, b: its bits select
    a6 = fit_width(reinterpret(a, SInt(4)), SInt(6))                    # a, sign-extended
    a6u = reinterpret(a6, UInt(6))
    z6 = Const(0, UInt(6))
    r0 = mux(b[0], a6u, z6)
    r1 = mux(b[1], cat(Const(0, UInt(1)), a6u[0:5]), z6)                # 2a
    r2 = mux(b[2], a6u, z6)
    r3 = mux(b[3], cat(Const(0, UInt(1)), a6u[0:5]), z6)                # 2a, subtracted
    t01 = (r0 + r1)[0:6]                                                # a * b[1:0], fits 6 bits signed
    t23 = (r2 - r3)[0:6]                                                # a * (b[2] - 2 b[3])
    if MULF in (1, 2):
        t01s = fit_width(reinterpret(t01, SInt(6)), SInt(8))
        t23s = reinterpret(cat(Const(0, UInt(2)), t23), SInt(8))        # << 2
        return reinterpret((t01s + t23s), UInt(9))[0:8], None
    # MULF 3: product = t01 + 4 t23; bits 2..7 = sext(t01[2:6]) + t23, its high half selected by the carry of the low
    u_lo, u_hi = t01[2:5], cat(t01[5], t01[5], t01[5])
    v_lo, v_hi = t23[0:3], t23[3:6]
    lo3 = u_lo + v_lo                                                   # 4 bits
    c = lo3[3]
    h0, h1 = (u_hi + v_hi)[0:3], (u_hi + v_hi + 1)[0:3]
    prod = cat(t01[0:2], lo3[0:3], mux(c, h1, h0))
    return prod, par(t01[0:2]) ^ par(lo3[0:3]) ^ mux(c, par(h1), par(h0))


def acc_add(a, pr):
    """11-bit accumulator + sign-extended 8-bit product, modulo 2^11: (sum, parity of the sum or None)."""
    if ADDF == 0:
        return (a + reinterpret(fit_width(reinterpret(pr, SInt(8)), SInt(WA)), UInt(WA)))[0:WA], None
    lo = a[0:8] + pr                                                    # 9 bits
    c, sgn, hi = lo[8], pr[7], a[8:11]
    hp, hm = (hi + 1)[0:3], (hi - 1)[0:3]
    if ADDF == 1:
        return cat(lo[0:8], mux(c ^ sgn, mux(c, hp, hm), hi)), None
    # high part: +1 (carry, product >= 0), -1 (no carry, product < 0) or unchanged; the carry selects last
    hi_n = mux(c, mux(sgn, hi, hp), mux(sgn, hm, hi))
    p_hi = mux(c, mux(sgn, par(hi), par(hp)), mux(sgn, par(hm), par(hi)))
    return cat(lo[0:8], hi_n), par(lo[0:8]) ^ p_hi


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
        if GOR:
            gor, gor_d = reg(1, "gor")       # = w_loaded & (cnt >= 2) & ~accf & ~word_end, computed one cycle ahead
            mac_go = gor
        else:
            mac_go = w_loaded & (cnt[1] | cnt[2]) & ~accf & ~word_end
        pop = mac_go & l_last & s[3] & s[4]
        commit = outf & wr_ready
        xfer = accf & (~outf | wr_ready)

        # W requests, chunk 0 first: one outstanding, re-issued in the cycle of the response
        wreq = ~wk[4] & (~wpend | rdw_valid) & (~errf if GATE_REQ else 1)
        wk_d <<= mux(wreq, (wk + 1)[0:5], wk)
        wpend_d <<= wreq | (wpend & ~rdw_valid)
        io.rdw_req <<= wreq
        io.rdw_addr <<= cat(wk[3], wk[0:3])         # index k: chunk k[3], row k[2:0] -> word l*2 + c

        # X requests: one outstanding, only while a slot is free for the response
        cnt_ge3 = cnt[2] | (cnt[1] & cnt[0])
        room = (pop if ROOM_POP else 0) | ~(cnt[2] | (cnt[1] & cnt[0] & rda_valid))
        xreq = ~xk[4] & (~xpend | rda_valid) & room & (~errf if GATE_REQ else 1)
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
        if GOR:     # the same expression on the next values; next word_end = mac_go & l_last & s[3]
            gor_d <<= wk_d[4] & ~wpend_d & (cnt_d[1] | cnt_d[2]) & ~accf_d & ~(mac_go & l_last & s[3])

        cv = (cnt + rda_valid)[0:3]
        if PRED:    # the parity of each next value, with the late select last: par(mux(e, a, b)) = mux(e, par(a), par(b))
            gw = [(wk, mux(wreq, par((wk + 1)[0:5]), par(wk))), (wpend, wpend_d)]
            gx = [(xk, mux(xreq, par((xk + 1)[0:5]), par(xk))), (xpend, xpend_d),
                  (cnt, mux(pop, par((cv - 2)[0:3]), par(cv)))]
            gm = [(s, mux(mac_go, par((s + 1)[0:5]), par(s))), (pv, pv_d), (accf, accf_d), (outf, outf_d),
                  (yk, mux(commit, par((yk + 1)[0:4]), par(yk)))]
            if GOR:
                gm.append((gor, gor_d))
        else:
            gw = [(wk, par(wk_d)), (wpend, wpend_d)]
            gx = [(xk, par(xk_d)), (xpend, xpend_d), (cnt, par(cnt_d))]
            gm = [(s, par(s_d)), (pv, pv_d), (accf, accf_d), (outf, outf_d), (yk, par(yk_d))]
            if GOR:
                gm.append((gor, gor_d))
        for name, grp in ((("c", gw + gx + gm),) if ONE_CTRL else (("cw", gw), ("cx", gx), ("cm", gm))):
            p, p_d = reg(1, f"p_{name}")
            p_d <<= xor_all([pd for _, pd in grp])
            checks.append(xor_all([par(r) for r, _ in grp] + [p]))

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
        w_head = by[0][0]                                 # the two W elements of this step
        if CSUM:
            # one parity bit for the whole ring (all W bits read) and a running parity of the bytes used in the
            # current rotation (one rotation = the 32 MAC steps of an X row); they are compared at the last step
            wsum, wsum_d = reg(1, "wsum")
            wrun, wrun_d = reg(1, "wrun")
            wsum_d <<= wsum ^ (rdw_valid & pin_w)
            wacc = wrun ^ par(w_head)
            wrun_d <<= mux(mac_go, wacc & ~pop, wrun)
            wchk = pop & (wacc ^ wsum)
        else:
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
            w_mate = mux(s[3], by[24][0], by[8][0])           # the other half of the same word
            w_par = mux(s[4], pheads[1], pheads[0])
            wchk = w_loaded & (par(w_head) ^ par(w_mate) ^ w_par)           # while loading, bytes are in transit
        if ERRW:
            errw, errw_d = reg(1, "errw")
            errw_d <<= wchk
        else:
            checks.append(wchk)

        # ------------------------------------------------------------------ X slots (parity per element)
        PW = 1 if CSUM else 4               # parity bits per X word: one, or one per element
        xa, xa_d = reg(16, "xa"); pxa, pxa_d = reg(PW, "pxa")
        xb, xb_d = reg(16, "xb"); pxb, pxb_d = reg(PW, "pxb")
        xp, xp_d = reg(16, "xp"); pxp, pxp_d = reg(PW, "pxp")
        xq, xq_d = reg(16, "xq"); pxq, pxq_d = reg(PW, "pxq")
        if CSUM:
            pin_x = par(io.rda_data)
        else:
            pin_x = cat(*[par(io.rda_data[4 * k:4 * k + 4]) for k in range(4)])
        # a response goes to slot number cnt (after a pop: cnt - 2); with a response cnt <= 3
        xa_en = pop | (rda_valid & ~cnt[0] & ~cnt[1])
        xb_en = pop | (rda_valid & cnt[0] & ~cnt[1])
        xp_en = rda_valid & cnt[1] & ~cnt[0]
        xq_en = rda_valid & cnt[1] & cnt[0]
        rot_a, rot_b = cat(xa[4:16], xb[0:4]), cat(xb[4:16], xa[0:4])        # the row, rotated by one element
        if CSUM:        # the parity of the row (pxa ^ pxb) does not change when the row rotates
            prot_a, prot_b = pxa, pxb
        else:
            prot_a, prot_b = cat(pxa[1:4], pxb[0]), cat(pxb[1:4], pxa[0])
        xa_d <<= mux(xa_en, mux(cnt_ge3, xp, io.rda_data), mux(mac_go, rot_a, xa))
        pxa_d <<= mux(xa_en, mux(cnt_ge3, pxp, pin_x), mux(mac_go, prot_a, pxa))
        xb_d <<= mux(xb_en, mux(cnt[2], xq, io.rda_data), mux(mac_go, rot_b, xb))
        pxb_d <<= mux(xb_en, mux(cnt[2], pxq, pin_x), mux(mac_go, prot_b, pxb))
        xp_d <<= mux(xp_en, io.rda_data, xp)
        pxp_d <<= mux(xp_en, pin_x, pxp)
        xq_d <<= mux(xq_en, io.rda_data, xq)
        pxq_d <<= mux(xq_en, pin_x, pxq)
        if CSUM:        # running parity of the elements used in this pass over the row (8 MAC steps), compared at its end
            xrun, xrun_d = reg(1, "xrun")
            xacc = xrun ^ par(xa[0:4])
            xrun_d <<= mux(mac_go, xacc & ~l_last, xrun)
            checks.append(mac_go & l_last & (xacc ^ pxa ^ pxb))
        else:
            checks.append(par(xa[0:4]) ^ pxa[0])

        # ------------------------------------------------------------------ MAC: 2 elements per step
        xs = reinterpret(xa[0:4], SInt(W_EL))
        zero = Const(0, UInt(WA))
        prs, prds, As, Bs, tots, a_ds, b_ds, ptots, pprs = [], [], [], [], [], [], [], [], []
        for j in range(2):
            wj = reinterpret(w_head[j * W_EL:(j + 1) * W_EL], SInt(W_EL))
            # product register: loads in every cycle; pv says whether it is accumulated
            pr, pr_d = reg(2 * W_EL, f"prod{j}")
            pr_e, ppr_e = smul(xa[0:4], w_head[j * W_EL:(j + 1) * W_EL])
            pr_d <<= pr_e
            pprs.append(par(pr_d) if ppr_e is None else ppr_e)
            # accumulator A (cleared when its value moves on), hold register B (first half of the word)
            a, a_d = reg(WA, f"acca{j}")
            b, b_d = reg(WA, f"accb{j}")
            total = Wire(UInt(WA), name=f"sum{j}")
            tot_e, ptot_e = acc_add(a, pr)
            total <<= tot_e
            ptots.append(par(total) if ptot_e is None else ptot_e)
            a_d <<= mux(pv, mux(half_end, zero, total), mux(xfer, zero, a))
            b_d <<= mux(half_end, total, b)
            prs.append(pr); prds.append(pr_d); As.append(a); Bs.append(b); tots.append(total); a_ds.append(a_d); b_ds.append(b_d)
        # parity: a computed value gets the parity of the computed value, a moved value takes its parity bit along
        if PROD_DUP:
            for j in range(2):
                dup(prs[j], prds[j], f"prod{j}")
        else:
            for k, g in enumerate([[0, 1]] if PROD_PAIR else [[0], [1]]):
                pp, pp_d = reg(1, f"pprod{k}")
                pp_d <<= xor_all([pprs[j] for j in g])
                checks.append(xor_all([par(prs[j]) for j in g] + [pp]))
        pas, pbs = [], []
        if ACC_DUP:
            for j in range(2):
                dup(As[j], a_ds[j], f"acca{j}")
                dup(Bs[j], b_ds[j], f"accb{j}")
                pas.append(par(As[j])); pbs.append(par(Bs[j]))
        else:
            for k, g in enumerate([[0, 1]] if ACC_PAIR else [[0], [1]]):
                pa, pa_d = reg(1, f"pacca{k}")
                pb, pb_d = reg(1, f"paccb{k}")
                ptotal = xor_all([ptots[j] for j in g])
                pa_d <<= mux(pv, ptotal & ~half_end, pa & ~xfer)
                pb_d <<= mux(half_end, ptotal, pb)
                checks.append(xor_all([par(As[j]) for j in g] + [pa]))
                if not NOB:     # B only holds: its parity bit goes with it to the output register, checked there
                    checks.append(xor_all([par(Bs[j]) for j in g] + [pb]))
                pas.append(pa); pbs.append(pb)
        # output register: lo half from B, hi half from A
        outs = []
        for nm, srcs in (("lo", Bs), ("hi", As)):
            for j in range(2):
                o, o_d = reg(WA, f"out{nm}{j}")
                o_d <<= mux(xfer, srcs[j], o)
                outs.append(o)
        ngrp = len(pas)                       # elements per parity bit: 2 // ngrp
        if OUT1:
            po, po_d = reg(1, "pout")
            po_d <<= mux(xfer, xor_all(pbs + pas), po)
            checks.append(xor_all([par(o) for o in outs] + [po]))
        else:
            for k, psrc in enumerate(pbs + pas):
                po, po_d = reg(1, f"pout{k}")
                po_d <<= mux(xfer, psrc, po)
                span = 2 // ngrp
                checks.append(xor_all([par(o) for o in outs[k * span:(k + 1) * span]] + [po]))

        # err flags: each loads the OR of a group of checks
        if SHUF:
            import random
            random.Random(SHUF).shuffle(checks)
        flags = []
        for g in range(NGRP):
            part = checks[g::NGRP]
            if g == 0:
                errf_d <<= or_all(part) | errf
            else:
                ef, ef_d = reg(1, f"errf{g}")
                ef_d <<= or_all(part)
                flags.append(ef)
        if ERRW:
            flags.append(errw)
        io.wr_valid <<= outf
        io.wr_addr <<= yk
        io.wr_data <<= cat(*outs)
        io.done <<= d1 & d2
        io.err <<= or_all([errf] + flags + [d1 ^ d2])       # the done flags differ: reported at once


def build():
    return Accel().to_netlist(MODULE, with_clock=True, with_reset=True)


if __name__ == "__main__":
    build().to_verilog_file("design.v")
