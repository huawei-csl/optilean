"""accel_core: read-once, three concurrent processes, short paths.

Two loaders (X and W) keep one request outstanding at all times and store all 16 words in rotating rings (W: 2 chunk
rings of 8 words, X: 8 row rings of 8 elements); the write position is kept one-hot, and a response is recognised
by `valid` alone (a response only arrives while a request is outstanding). The engine computes the Y words in the
order (r, 0) r = 0..7, (r, 1) r = 0..7: 8 steps of one X element times one W word, pipelined operands | radix-4 Booth
rows | carry-save accumulate (a 4:2 compressor per bit, sum and carry vectors registered). After the last step the
operand is 0, and the compressor resolves its own carries (two positions per cycle) before the word moves to the
output register.
"""
from __future__ import annotations
from spire import Bool, Component, IORecord, Input, Output, UInt
from spire.control_structures import else_, if_
from spire.expr import Const, Register, SInt, cat, fit_width, mux, reinterpret

MODULE = "accel_core"
WORST_CYCLES = 519
KMAX = 16
GROUP_BITS = 12
SHUFFLE_SEED = 49
RSEL_XF = 5
XTH_XF = 7


def muxn(sel, items):
    items = list(items)
    b = 0
    while len(items) > 1:
        items = [mux(sel[b], items[i + 1], items[i]) for i in range(0, len(items), 2)]
        b += 1
    return items[0]


def maj(a, b, c):
    return (a & b) | (a & c) | (b & c)


class Accel(Component):
    def __init__(self):
        self.io = IORecord(
            rda_req=Output(UInt(1)), rda_addr=Output(UInt(4)), rda_valid=Input(UInt(1)), rda_data=Input(UInt(16)),
            rdw_req=Output(UInt(1)), rdw_addr=Output(UInt(4)), rdw_valid=Input(UInt(1)), rdw_data=Input(UInt(16)),
            wr_valid=Output(UInt(1)), wr_addr=Output(UInt(4)), wr_data=Output(UInt(44)),
            wr_ready=Input(UInt(1)), done=Output(UInt(1)))
        self.elaborate()

    def elaborate(self):
        io = self.io

        def dreg(typ, name):
            return Register(typ, name=name, reset=False)

        ctl = []                                              # (register, start value), loaded in the first cycle

        def creg(typ, init, name):
            reg = Register(typ, name=name, reset=False)
            ctl.append((reg, init))
            return reg

        first = Register(UInt(1), init=1, name="first")       # the first cycle after reset
        first <<= 0

        def loader(tag, req, valid):
            c = Register(UInt(5), init=0, name=f"c{tag}")          # words received
            d = fit_width(c + 1, UInt(5))                          # c + 1
            pend = creg(UInt(1), 0, f"p{tag}")
            v = valid
            nxt = mux(v, d, c)
            c <<= nxt
            rq = mux(v, ~d[4], ~c[4] & ~pend)
            req <<= rq & ~first
            pend <<= mux(v, ~d[4], pend | ~c[4])
            return c, d, nxt, v

        # ---- X loader: 22 words (rows 0..7, then 0..2 again), instance m = n/2 in ring m mod 5; a word is requested
        # only while its ring holds no complete row that is still needed
        cx = Register(UInt(5), init=0, name="cx")              # words received
        px = creg(UInt(1), 0, "px")
        xrow = creg(UInt(5), 1, "xrow")                        # one-hot: the ring of the next X word
        xth = creg(UInt(5), 0, "xth")                          # bit q: ring q holds a complete row still needed
        vx = io.rda_valid
        c1 = cx[0]
        c2 = c1 & cx[1]
        c3 = c2 & cx[2]
        c4 = c3 & cx[3]
        nx = cat(cx[0] ^ vx, cx[1] ^ (vx & c1), cx[2] ^ (vx & c2), cx[3] ^ (vx & c3), cx[4] ^ (vx & c4))   # cx + vx
        cx <<= nx
        xrot = cat(xrow[4], xrow[0:4])
        okc = Const(0, UInt(1))                                # the ring of word cx is free
        okd = Const(0, UInt(1))                                # the ring after it is free
        for q in range(5):
            okc = okc | (xrow[q] & ~xth[q])
            okd = okd | (xrot[q] & ~xth[q])
        lt22 = ~(cx[4] & cx[2] & cx[1])                        # cx < 22
        dlt22 = ~(cx[4] & cx[2] & ~cx[1])                      # cx + 1 < 22, for an odd cx
        rqv = mux(cx[0], dlt22 & okd, Const(1, UInt(1)))       # with a response: word cx + 1
        rqn = ~px & lt22 & okc
        rqx = mux(vx, rqv, rqn)
        io.rda_req <<= rqx & ~first
        px <<= mux(vx, rqv, px | (lt22 & okc))
        cw, dw, nw, vw = loader("w", io.rdw_req, io.rdw_valid)
        io.rda_addr <<= nx[0:4]
        io.rdw_addr <<= cat(nw[3], nw[0:3])

        def rep(b, n):
            return cat(*[b] * n)

        # ---- W: 2 chunk rings of 8 words (slot s in bits 16s..), rotating every cycle; tg: the slot of the next word
        wr = [dreg(UInt(128), f"wr{j}") for j in range(2)]
        tg_ = creg(UInt(8), 0x80, "tg0")
        tgs = [tg_, tg_]
        wsels = [creg(UInt(2), 1, f"wsel{h}") for h in range(2)]   # the chunk of the next word
        tg_ <<= mux(vw, tg_, cat(tg_[1:8], tg_[0]))
        for h in range(2):
            wsels[h] <<= mux(vw, cat(~dw[4] & ~dw[3], ~dw[4] & dw[3]), wsels[h])
        for j in range(2):
            parts = []
            for s in range(8):
                nx_ = 16 * ((s + 1) % 8)
                for h in range(2):
                    we = wsels[h][j] & tgs[h][s]      # (the slot of the next word: nothing needed is in it)
                    parts.append(mux(we, io.rdw_data[8 * h:8 * h + 8], wr[j][nx_ + 8 * h:nx_ + 8 * h + 8]))
            wr[j] <<= cat(*parts)

        # ---- X: 8 row rings of 8 elements (slot s in bits 4s..) ----
        xr = [dreg(UInt(32), f"xr{q}") for q in range(5)]
        xm = creg(UInt(8), 0x87, "xm")          # bit s: slot s takes an element of the next X word
        rot = cat(xm[1:8], xm[0])
        xm <<= mux(vx, ~rot, rot)
        xrow <<= mux(vx & cx[0], xrot, xrow)
        ppcs = [creg(UInt(4), 1, f"ppc{g}") for g in range(4)]   # one-hot: the phase mod 4 (a copy per element)
        for g in range(4):
            ppcs[g] <<= cat(ppcs[g][3], ppcs[g][0:3])
        dj = []                                 # the element for the slots s with s % 4 == j
        for j in range(4):
            t = None
            for m in range(4):
                term = rep(ppcs[j][(m - j - 1) % 4], 4) & io.rda_data[4 * m:4 * m + 4]
                t = term if t is None else (t | term)
            dj.append(t)
        dins = [dj[s % 4] for s in range(8)]
        for q in range(5):
            parts = []
            rowv = xrow[q] & ~xth[q]
            for s in range(8):
                we = rowv & xm[s]
                nx_ = 4 * ((s + 1) % 8)
                parts.append(mux(we, dins[s], xr[q][nx_:nx_ + 4]))
            xr[q] <<= cat(*parts)

        # ---- engine ----
        wi = creg(UInt(5), 0, "wi")
        k = creg(UInt(5), 0, "k")
        o_valid = creg(UInt(1), 0, "o_valid")
        kx = creg(UInt(1), 0, "kx")                           # k == KMAX
        o_addr = dreg(UInt(4), "o_addr")
        opw = dreg(UInt(16), "opw")

        ROWS = [0, 1, 2, 3, 4, 5, 6, 7, 3, 4, 5, 6, 7, 0, 1, 2]
        REL = [1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0]
        yrow = creg(UInt(3), 0, "yrow")                       # the row of Y word wi
        yrel = creg(UInt(1), 1, "yrel")                       # its ring is free afterwards
        r = yrow
        relok = yrel
        jc = creg(UInt(1), 0, "jc")                           # copy of wi[3]
        J = wi[3]
        fin = wi[4]
        rdy = io.wr_ready
        rsel = creg(UInt(5), 1, "rsel")                       # one-hot: the ring of Y word wi (wi mod 5)
        x_ok = rsel[0] & xth[0]
        for q in range(1, 5):
            x_ok = x_ok | (rsel[q] & xth[q])
        w_ok = cw[4] | (cw[3] & ~J)
        start = ~fin & x_ok & w_ok
        k0 = k == 0
        xfer = kx & (~o_valid | rdy)
        k <<= mux(k0, mux(start, Const(1, UInt(5)), Const(0, UInt(5))),
                  mux(kx, mux(xfer, Const(0, UInt(5)), Const(KMAX, UInt(5))), fit_width(k + 1, UInt(5))))
        kl = creg(UInt(1), 0, "kl")                           # k == KMAX - 1
        kl <<= k == KMAX - 2
        klast = kl
        klt7 = (k[3:5] == 0) & (k[0:3] != 7)
        kx <<= klast | (kx & ~xfer)
        # copies of kx and o_valid, two per output element, and what follows from them
        kxc = creg(UInt(9), 0, "kxc")
        ovc = creg(UInt(9), 0, "ovc")
        xf = [kxc[n] & (~ovc[n] | rdy) for n in range(9)]
        kxc <<= cat(*[klast | (kxc[n] & ~xf[n]) for n in range(9)])
        ovc <<= cat(*[xf[n] | (ovc[n] & ~rdy) for n in range(9)])
        clr = creg(UInt(4), 15, "clr")                        # k < 2
        nclr = creg(UInt(4), 0, "nclr")                       # not (k < 2)
        ew = creg(UInt(4), 15, "ew")                          # k < 8
        clr <<= cat(*[k0 | xf[2 * c] for c in range(4)])
        nclr <<= cat(*[~(k0 | xf[4 * (c // 2) + 1]) for c in range(4)])
        ew <<= cat(*[klt7 | xf[2 * c] for c in range(4)])
        rrot = cat(rsel[4], rsel[0:4])
        rsel <<= mux(xf[RSEL_XF], rrot, rsel)
        xth <<= (xth | (rep(vx & cx[0], 5) & xrow)) & ~(rep(xf[XTH_XF] & relok, 5) & rsel)
        tap = rep(rsel[0], 4) & xr[0][0:4]
        for q in range(1, 5):
            tap = tap | (rep(rsel[q], 4) & xr[q][0:4])
        opw <<= mux(jc, wr[1][0:16], wr[0][0:16])

        zero = Const(0, UInt(1))
        od = []
        for c in range(4):
            opx = dreg(UInt(4), f"opx{c}")
            opx <<= tap & rep(ew[c], 4)
            x0, x1, x2, x3 = opx[0], opx[1], opx[2], opx[3]
            one0, two0, neg0 = x0, x1 & ~x0, x1
            one1, two1, neg1 = x2 ^ x1, (x3 & ~x2 & ~x1) | (~x3 & x2 & x1), x3
            w = opw[4 * c:4 * c + 4]
            wext = cat(w, w[3], w[3])
            wsh = cat(zero, w, w[3])
            ra = ((rep(one0, 6) & wext) | (rep(two0, 6) & wsh)) ^ rep(neg0, 6)
            rb = ((rep(one1, 6) & wext) | (rep(two1, 6) & wsh)) ^ rep(neg1, 6)
            # the rows, their negate bits, and the two sign bits a, b from bit 7 on: 15 (a + b) mod 16 = (st, st, st, se)
            pq = dreg(UInt(16), f"pq{c}")
            pq <<= cat(ra, rb, neg0, neg1, ra[5] ^ rb[5], ra[5] | rb[5])
            pa, pb, na, nb, se, st = pq[0:6], pq[6:12], pq[12], pq[13], pq[14], pq[15]
            sv = dreg(UInt(11), f"as{c}")
            cv = dreg(UInt(11), f"ac{c}")
            A = cat(pa, pa[5], se, st, st, st)
            B = cat(nb, nb, pb[0:5], zero, zero, zero, zero)
            sum1 = sv ^ cv ^ A
            cout = (sv & cv) | (sv & A) | (cv & A)
            cin = cat(nb, cout[0:10])
            s_n = sum1 ^ B ^ cin
            c2 = (sum1 & B) | (sum1 & cin) | (B & cin)
            c_n = cat(na, c2[0:10])
            sv <<= s_n & rep(~clr[c], 11)
            cv <<= c_n & rep(nclr[c], 11)
            o = dreg(UInt(11), f"od{c}")
            o <<= cat(mux(xf[2 * c], sv[0:6], o[0:6]), mux(xf[2 * c + 1], sv[6:11], o[6:11]))
            od.append(o)
        with if_(xf[8]):
            o_addr <<= cat(J, r)
        # wi + 1: its low three bits are all ones exactly when r = 7
        with if_(xf[8]):
            wi <<= fit_width(wi + 1, UInt(5))
            yrow <<= muxn(wi[0:4], [Const(ROWS[(v + 1) % 16], UInt(3)) for v in range(16)])
            yrel <<= muxn(wi[0:4], [Const(REL[(v + 1) % 16], UInt(1)) for v in range(16)])
            jc <<= wi[3] ^ (wi[0] & wi[1] & wi[2])
        o_valid <<= xfer | (o_valid & ~rdy)
        io.wr_valid <<= o_valid & ~first
        io.wr_addr <<= o_addr
        io.wr_data <<= cat(*od)
        io.done <<= fin & ~o_valid & ~first

        # ---- the first cycle: the start values of the control registers. Copies of `first` share the load; the
        # counters cx and cw (the only other registers with a reset) are 0 in that cycle and keep the copies apart
        zeros = [cx[b] for b in range(5)] + [cw[b] for b in range(5)]
        import random as _rnd
        if SHUFFLE_SEED:
            _rnd.Random(SHUFFLE_SEED).shuffle(ctl)             # which control registers share a copy of `first`
        groups, cur, bits = [], [], 0
        for reg, init in ctl:
            cur.append((reg, init))
            bits += reg.typ.width
            if bits >= GROUP_BITS:
                groups.append(cur)
                cur, bits = [], 0
        if cur:
            groups.append(cur)
        assert len(groups) <= len(zeros) + 1, len(groups)
        for gi_, grp in enumerate(groups):
            if gi_ == 0:
                fc = first
            else:
                fc = Register(UInt(1), init=1, name=f"first{gi_}")
                fc <<= first & zeros[gi_ - 1]
            with if_(fc):
                for reg, init in grp:
                    reg <<= init


def build():
    return Accel().to_netlist(MODULE, with_clock=True, with_reset=True)


if __name__ == "__main__":
    build().to_verilog_file("design.v")
