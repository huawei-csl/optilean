"""accel_core, variant `seqstream`: two-pass streaming core with a round-based controller.

Y word (r, j) = sum_l X(r,l) * W(l, chunk j).  One pass per output chunk j:
  - 8 load rounds: the 8 W words of chunk j are shifted into a 128-bit ring;
  - 16 row rounds (r, h): X word (r, h) is read into xw; 8 compute cycles: each X element is consumed in two
    cycles (two radix-4 Booth digits), each adding {0, +-w, +-2w} << {0, 2} of the ring's head word to four
    accumulators; the ring rotates and xw shifts by one element every second cycle;
  - after (r, 1) the four accumulators are the Y word; it is written during the wait of the next round.
A round is ISSUE (one cycle, the round's read request), WAIT (its response and the pending write, both within
one bounded-service window), then COMP for row rounds. One request outstanding at most.
Worst case: 49 rounds * 21 + 32 * 8 = 1285 cycles.
"""
from __future__ import annotations

from spire import Component, IORecord, Input, Output, UInt
from spire.expr import Const, Register, cat, mux

MODULE = "accel_core"
WORST_CYCLES = 494
N, WA = 4, 11
NG = 2
KNOB = 92754552
CH = (3, 3)
TOPFORM = 2
_kn = [0]
POLS = {}


def kb():
    """next bit of the variant word: which of two forms, equal in every reachable state, a signal is built in"""
    b = (KNOB >> _kn[0]) & 1
    _kn[0] += 1
    return b



def rep(b, n):
    return cat(*([b] * n))


def or_all(xs):
    r = xs[0]
    for x in xs[1:]:
        r = r | x
    return r


def booth_pp(w, sel, neg):
    wb = [w[i] for i in range(4)]

    def wext(n):
        return None if n < 0 else wb[min(n, 3)]

    bits = []
    for i in range(7):
        terms = [sel[s] & wext(i - s) for s in range(4) if wext(i - s) is not None]
        bits.append(or_all(terms) ^ neg)
    sign = (or_all(list(sel)) & wb[3]) ^ neg
    return cat(*bits, *([sign] * (WA - 7)))


def booth_bits7(w, sel, neg):
    """Bits 0..6 of (w << s) for the one-hot sel, inverted when neg; bit 6 is the sign."""
    wb = [w[i] for i in range(4)]

    def wext(n):
        return None if n < 0 else wb[min(n, 3)]

    bits = []
    for i in range(7):
        terms = [sel[s] & wext(i - s) for s in range(4) if wext(i - s) is not None]
        bits.append(or_all(terms) ^ neg)
    return bits


class AccelSeqStream(Component):
    def __init__(self):
        self.io = IORecord(
            rda_req=Output(UInt(1)), rda_addr=Output(UInt(4)), rda_valid=Input(UInt(1)), rda_data=Input(UInt(16)),
            rdw_req=Output(UInt(1)), rdw_addr=Output(UInt(4)), rdw_valid=Input(UInt(1)), rdw_data=Input(UInt(16)),
            wr_valid=Output(UInt(1)), wr_addr=Output(UInt(4)), wr_data=Output(UInt(N * WA)),
            wr_ready=Input(UInt(1)),
            done=Output(UInt(1)),
        )
        self.elaborate()

    def elaborate(self):
        io = self.io
        _kn[0] = 0
        rc = Register(UInt(7), init=8, name="rc")          # round: [6] final, [5] pass, [4] row round, [3:0]
        wpend = Register(UInt(1), init=0, name="wpend")
        got = Register(UInt(1), reset=False, name="got")
        steph = Register(UInt(2), init=0, name="steph")    # step[2:1]; step[0] is the strobe register shr
        shr = Register(UInt(1), init=0, name="shr")
        ring = Register(UInt(128), reset=False, name="ring")
        xw = Register(UInt(16), reset=False, name="xw")
        acc = [Register(UInt(WA), reset=False, name=f"acc{c}") for c in range(N)]

        # one-hot copies of the controller state (registered, equal to the decodes of `st` in every cycle)
        issr = Register(UInt(1), init=1, name="issr")      # st == ISSUE
        waitr = Register(UInt(1), init=0, name="waitr")    # st == WAIT
        lastr = Register(UInt(1), init=0, name="lastr")    # st == COMP and step == 7
        runr = [Register(UInt(1), init=g, name=f"runr{g}") for g in range(NG)]   # st == COMP (group 1: complement)
        in_issue = issr
        in_wait = waitr
        in_comp = runr[0]
        in_done = ~issr & ~waitr & (runr[1] if kb() else ~runr[0])   # DONE: none of the three
        fin = rc[6]
        rowr = rc[4]
        loadr = ~rc[4] & ~rc[6]

        # the pending write is the row before the current round's: no write counter
        rowm1 = (rc[1:4] - 1)[0:3]
        # write buffer: a finished row moves from the accumulators into wbuf (when it is free) and is written from
        # there, so the next row is computed while the write waits for wr_ready
        wbuf = Register(UInt(N * WA), reset=False, name="wbuf")
        wba = Register(UInt(4), reset=False, name="wba")
        wbv = Register(UInt(1), init=0, name="wbv")
        fd2 = Register(UInt(1), init=0, name="fd2")        # = d2 & ~wbv: the row is final and the buffer is free
        # the row before the current one (rc[3:1] - 1), written out; 7 in a load or final round
        acc_addr = cat(mux(rc[4], rc[5], rc[6]), ~rc[1] | ~rc[4], ~(rc[2] ^ rc[1]) | ~rc[4], (rc[3] ^ (~rc[1] & ~rc[2])) | ~rc[4])
        io.wr_addr <<= wba
        io.wr_data <<= wbuf
        io.wr_valid <<= wbv
        io.done <<= in_done

        # X prefetcher: the next X word is requested when the round takes its word out of the capture register
        xc = Register(UInt(16), reset=False, name="xc")
        xv = Register(UInt(1), init=0, name="xv")          # xc holds the next X word
        first = Register(UInt(1), init=1, name="first")    # the first cycle after reset
        xwv = Register(UInt(1), init=0, name="xwv")        # xw holds the word of the current / next row round
        # xw is free (no word, or its word is in its last step): the next word is taken, from xc or as it arrives
        fxv = Register(UInt(1), init=0, name="fxv")        # = lastr & xv: xw takes xc
        fe = Register(UInt(1), init=1, name="fe")          # = (~xwv | lastr) & ~xv: xw takes a word that arrives
        tkin = fe & io.rda_valid
        tk = fxv | tkin
        # the address after the word taken: rc + 1 (taken for the round rc) or rc + 2 (taken in the last step)
        inc4x = (cat(Const(1, UInt(1)), rc[0:4]) + cat(xwv, Const(1, UInt(4))))[1:5]
        noreq = rc[5] & rc[4] & rc[3] & rc[2] & rc[1] & (rc[0] ^ lastr)      # the word taken is the last one
        xreq = first | (tk & ~noreq)
        io.rda_req <<= xreq
        io.rda_addr <<= mux(first, Const(0, UInt(4)), mux(rc[4], inc4x, Const(1, UInt(4))))
        first <<= Const(0, UInt(1))
        xv_nx = (io.rda_valid | xv) & ~tk
        xv <<= xv_nx
        xc <<= mux(io.rda_valid, io.rda_data, xc)
        xwv_nx = tk | (xwv & ~lastr)
        xwv <<= xwv_nx
        got_n = got | io.rdw_valid
        got_t = got | io.rdw_valid
        d1 = Register(UInt(1), reset=False, name="d1")
        d2 = Register(UInt(1), reset=False, name="d2")
        d1 <<= in_wait
        d2_d = d1 & in_wait
        if not kb():
            d2_d = d2_d & ~runr[0]
        if not kb():
            d2_d = d2_d & ~issr
        d2 <<= d2_d
        wfire = wpend & ((in_wait & fd2) | in_comp)
        wbv_nx = wfire | (wbv & ~io.wr_ready)
        wbv <<= wbv_nx
        fd2 <<= d2_d & ~wbv_nx
        wbs = Register(UInt(1), init=1, name="wbs")        # = ~wbv, for the buffer's load multiplexers
        wbs <<= ~wbv_nx
        wbuf <<= mux(wbs, cat(*acc), wbuf)
        wba <<= mux(wbs, acc_addr, wba)
        # registered products of the state: the strobes below are two levels from registers
        ca = Register(UInt(1), init=0, name="ca")          # = waitr & rc[4] & got & ~wpend: the row round starts
        cbw = Register(UInt(1), init=0, name="cbw")        # = waitr & rc[4] & got & wpend & d2: ... when the write goes
        crun = Register(UInt(1), init=0, name="crun")      # = runr & ~lastr
        wlk = Register(UInt(1), init=0, name="wlk")        # = wl & ~wpend
        wlp = Register(UInt(1), init=0, name="wlp")        # = wl & wpend & d2
        exit_row = ca | cbw
        exit_fin = in_wait & rc[6] & got_n & ~wpend & (~wbv | io.wr_ready)
        hi = shr
        last = lastr
        inc = (rc + 1)[0:7]
        # the next round, bit by bit (equal to inc with bit 3 patched, for every round counter that occurs)
        c3 = rc[0] & rc[1] & rc[2]
        c5 = rc[4] & rc[3] & c3
        rc_nx = cat(~rc[0], rc[1] ^ rc[0], rc[2] ^ (rc[0] & rc[1]), mux(rc[4], rc[3] | c3, ~c3),
                    mux(rc[4], ~(rc[3] & c3), c3), rc[5] ^ c5, rc[6] | (rc[5] & c5))
        wl = Register(UInt(1), init=0, name="wl")          # st == WAIT in a load round
        got_l = got | io.rdw_valid
        ex_l = got_l & (wlk | wlp)
        exit_ = ex_l | exit_row | exit_fin
        adv = ex_l | last
        # a load round that is followed by another one issues that round's request with its own last cycle
        chain = ex_l & ~(rc[0] & rc[1] & rc[2])
        io.rdw_req <<= (in_issue & loadr) | chain
        io.rdw_addr <<= cat(rc[5], mux(in_issue, rc[0:3], inc[0:3]))
        wl <<= (in_issue & loadr) | (wl & ~ex_l) | chain
        # the same advance strobe in a second form (st == WAIT in a load round is also `wl`), one per half of rc
        adv_b = ex_l | last
        l15 = Register(UInt(1), init=0, name="l15")      # = lastr & (rc[0:5] == 31): the pass ends
        rc <<= cat(mux(adv, rc_nx[0:4], rc[0:4]), mux(adv_b, rc_nx[4], rc[4]), rc[5] ^ l15, rc[6] | (rc[5] & l15))
        iss_nx = (ex_l & rc[0] & rc[1] & rc[2]) | (last & rc[0])
        # after an even word the odd one follows without an ISSUE cycle
        wait_nx = in_issue | (in_wait & ~exit_) | chain | (last & ~rc[0])
        kb(), kb()
        comp_nx = exit_row | crun
        done_nx = in_done | exit_fin
        issr <<= iss_nx
        waitr <<= wait_nx
        last_nx = (runr[0] if kb() else ~runr[1]) & ~hi & steph[0] & steph[1]
        lastr <<= last_nx
        l15 <<= last_nx & rc[0] & rc[1] & rc[2] & rc[3] & rc[4]
        fxv <<= last_nx & xv_nx
        xs = Register(UInt(1), init=0, name="xs")          # = shr & ~lastr: xw shifts
        xh = Register(UInt(1), init=0, name="xh")          # = xwv & ~lastr & ~shr: xw holds
        xs <<= ~hi & in_comp & ~(steph[0] & steph[1])
        xh <<= xwv_nx & ~last_nx & ~(~hi & in_comp)
        fe <<= (~xwv_nx | last_nx) & ~xv_nx
        got <<= mux(in_issue, fin | (rc[4] & xwv_nx), (in_wait & ~exit_ & (got_t | (rc[4] & xwv_nx))) | (last & ~rc[0] & xwv_nx))
        wpend <<= (last & rc[0]) | (wpend & ~wfire)
        ca <<= xwv_nx & ((issr & rc[4] & ~wpend) | (lastr & ~rc[0]) | (waitr & rc[4] & ~got & (~wpend | fd2)))
        cbw <<= waitr & rc[4] & wpend & xwv_nx & ~fd2 & (~wbv | io.wr_ready) & ~cbw
        crun <<= exit_row | (crun & ~(~hi & steph[0] & steph[1]))
        wlk <<= (issr & loadr & ~wpend) | (wlk & ~(got_l & rc[0] & rc[1] & rc[2])) | wlp
        wlp <<= wl & wpend & d1 & ~fd2 & (~wbv | io.wr_ready)
        steph <<= mux((~runr[1] if kb() else in_comp) & hi, (steph + 1)[0:2], steph)
        # precomputed (registered) strobes: functions of the next state, so they equal the same functions of the
        # current state in every cycle
        # shift strobes (= step[0], nonzero only in COMP), in several forms so that each drives a part of the ring
        strobe, strobe_v = {}, {}
        for nm, dflt in (("shb", 1), ("shc", 0), ("shd", 1), ("she", 0)):
            POLS[nm] = dflt ^ kb()                         # 1: stored in complement form
            strobe[nm] = Register(UInt(1), init=POLS[nm], name=nm)
            strobe_v[nm] = ~strobe[nm] if POLS[nm] else strobe[nm]
        # per group of lanes: the Booth controls of the current digit
        selr = [[Register(UInt(1), reset=False, name=f"sel{g}_{s}") for s in range(4)] for g in range(NG)]
        negr = [Register(UInt(1), reset=False, name=f"negr{g}") for g in range(NG)]
        hi_nx = ~hi & (~runr[1] if kb() else runr[0])
        xw_nx = mux(strobe_v["shc"], cat(xw[4:16], Const(0, UInt(4))), xw)
        xw <<= (rep(fxv, 16) & xc) | (rep(tkin, 16) & io.rda_data) | (rep(xs, 16) & cat(xw[4:16], Const(0, UInt(4)))) | (rep(xh, 16) & xw)
        shs = [shr, strobe_v["she"], strobe_v["shd"], strobe_v["shb"]]
        off = kb() + 2 * kb()
        shs = shs[off:] + shs[:off]
        # the complement of each ring strobe in a register of its own: the ring's multiplexers take both forms
        twin = [Register(UInt(1), init=1, name=f"tw{g}") for g in range(4)]
        for g in range(4):
            twin[g] <<= ~hi_nx if g % 2 == 0 else ~(~hi & ~runr[1])
        tws = twin[off:] + twin[:off]
        rw = [ring[16 * k:16 * k + 16] for k in range(8)]
        rnx = []
        for k in range(8):
            src_k = rw[k + 1] if k < 7 else mux(io.rdw_valid, io.rdw_data, rw[0])
            rnx.append((rep(io.rdw_valid | shs[k // 2], 16) & src_k) | (rep(~io.rdw_valid & tws[k // 2], 16) & rw[k]))
        ring <<= cat(*rnx)
        shr <<= hi_nx
        for nm, d_runr1, d_iss, d_wait in (("shb", 1, 0, 0), ("shc", 0, 1, 0), ("shd", 1, 0, 1), ("she", 0, 1, 1)):
            v = ~hi & (~runr[1] if d_runr1 ^ kb() else runr[0])
            if d_iss ^ kb():
                v = v & ~issr
            if d_wait ^ kb():
                v = v & ~waitr
            strobe[nm] <<= ~v if POLS[nm] else v
        for g in range(NG):
            runr[g] <<= comp_nx if g == 0 else ~comp_nx
        x = [xw_nx[i] for i in range(4)]
        # low digit (hi_nx = 0): bits (x1, x0, 0); high digit: bits (x3, x2, x1)
        nh = hi | (runr[1] if kb() else ~runr[0])          # = ~hi_nx
        # (a high digit follows a low digit of the same element: xw itself, not shifted and not loaded)
        sel_d = [nh & x[0], nh & x[1] & ~x[0], hi_nx & (xw[2] ^ xw[1]),
                 hi_nx & ((xw[3] & ~xw[2] & ~xw[1]) | (~xw[3] & xw[2] & xw[1]))]
        nhb = hi | (~runr[0] if kb() else runr[1])
        b2 = mux(nhb, x[1], xw[3])
        # the controls are registered already gated with COMP (they are zero outside it)
        sel_d = [d & comp_nx for d in sel_d]
        b2 = b2 & comp_nx
        for s in range(4):
            for g in range(NG):
                selr[g][s] <<= sel_d[s] if g == 0 else ~sel_d[s]
        for g in range(NG):
            negr[g] <<= b2 if g == 0 else ~b2
        # stage P: registered partial products (bits 0..5 and the sign), the carry-in one cycle behind
        ppr = [Register(UInt(7), reset=False, name=f"ppr{c}") for c in range(N)]
        ngp = Register(UInt(1), reset=False, name="ngp")
        kk = [Register(UInt(2), reset=False, name=f"kk{c}") for c in range(N)]   # saved carries into bits 3 and 6
        gsel = [[selr[g][s] if g == 0 else ~selr[g][s] for s in range(4)] for g in range(NG)]
        gneg = [negr[g] if g == 0 else ~negr[g] for g in range(NG)]
        lneg = [negr[0], ~negr[1], negr[0], ~negr[1]]
        ngp <<= gneg[0]
        LG = kb()
        clrr = Register(UInt(1), init=0, name="clrr")     # = in_comp & step == 0 & ~rc[0]: clear in the first step
        clrr <<= exit_row & ~rc[0]
        nclr = ~clrr
        C0, C1 = CH[0], CH[1]
        C2 = WA - C0 - C1
        for c in range(N):
            ppr[c] <<= cat(*booth_bits7(ring[4 * c:4 * c + 4], gsel[(c // 2) if LG else (c % 2)], lneg[c]))
            p, a, k = ppr[c], acc[c], kk[c]
            pb = [p[i] if i < 6 else p[6] for i in range(WA)]
            s0 = cat(ngp, a[0:C0]) + cat(ngp, *pb[0:C0])            # (chunk + pp chunk + cin) << 1
            s1 = cat(k[0], a[C0:C0 + C1]) + cat(k[0], *pb[C0:C0 + C1])
            bits = [s0[1 + i] & nclr for i in range(C0)] + [s1[1 + i] & nclr for i in range(C1)]
            sg, cin = p[6], k[1]
            inc, dec = cin & ~sg, sg & ~cin
            all1 = all0 = None
            lo = C0 + C1
            for b in range(C2):
                if TOPFORM == 1:
                    t = (cin ^ sg) if b == 0 else ((cin ^ sg) & mux(sg, all0, all1))
                elif TOPFORM == 2:
                    t = (cin ^ sg) if b == 0 else mux(sg, ~cin & all0, cin & all1)
                else:
                    t = (inc | dec) if b == 0 else ((inc & all1) | (dec & all0))
                bits.append((a[lo + b] ^ t) & nclr)
                all1 = a[lo + b] if b == 0 else (all1 & a[lo + b])
                all0 = ~a[lo + b] if b == 0 else (all0 & ~a[lo + b])
            acc[c] <<= cat(*bits)
            kk[c] <<= cat(s0[C0 + 1] & nclr, s1[C1 + 1] & nclr)


def build():
    return AccelSeqStream().to_netlist(MODULE, with_clock=True, with_reset=True)


if __name__ == "__main__":
    build().to_verilog_file("design.v")
