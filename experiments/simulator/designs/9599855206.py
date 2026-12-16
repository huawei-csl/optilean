"""accel_core: ring77 (read once into free-running rings, write while reading) with the ring entry decided one
cycle ahead: the pair's words wait in the staging registers and enter the rings in the cycle after `both`."""
import os
from spire import Bool, Component, IORecord, Input, Output, UInt
from spire.expr import Const, Register, SInt, cat, fit_width, mux, reinterpret

MODULE = "accel_core"
WORST_CYCLES = 520
P0 = 7
NF = 2                     # copies of the control flops behind fire / hold / both
PRESET = (-8 * (16 + 64)) % (1 << 11)    # what the inverted sign bits of 8 terms add, taken off at the start
KN = {"K": 101148, "B": 794752, "F": 171080848, "NHC": 4, "NFD": 1, "NB": 2, "DX": 1, "FP": 12, "G": 15, "CG": 0, "KP": 10, "XE2": 1, "NC": 4, "RS": 1, "AV": 1, "SEGS": [0, 2, 4, 6, 8, 11], "RB": 7, "DW": 0, "NCR": 1, "OA": 1, "PF": 0, "R1": 1, "W1": 1, "XG": 0}
K = KN["K"]
NHC, NFD, NB = KN["NHC"], KN["NFD"], KN["NB"]
NCOPY = KN["NC"]
SEGS = tuple(KN["SEGS"])
RB = KN["RB"]              # the output stage resolves the carries below bit RB; the port the rest


def pick(key, idx, n):
    """Which copy a consumer uses: digit idx (base 4) of knob key, mod n."""
    return (KN[key] >> (2 * idx)) % 4 % n


def kb(n):
    return (K >> n) & 1


def or_all(xs):
    xs = list(xs)
    while len(xs) > 1:
        xs = [xs[i] | xs[i + 1] if i + 1 < len(xs) else xs[i] for i in range(0, len(xs), 2)]
    return xs[0]


def phi(j3, j0):
    t = fit_width(j3 + 3, UInt(3))
    return cat(t[0:2], t[2] ^ j0)


class AccelRing(Component):
    def __init__(self):
        self.io = IORecord(
            rda_req=Output(UInt(1)), rda_addr=Output(UInt(4)), rda_valid=Input(UInt(1)), rda_data=Input(UInt(16)),
            rdw_req=Output(UInt(1)), rdw_addr=Output(UInt(4)), rdw_valid=Input(UInt(1)), rdw_data=Input(UInt(16)),
            wr_valid=Output(UInt(1)), wr_addr=Output(UInt(4)), wr_data=Output(UInt(44)),
            wr_ready=Input(UInt(1)),
            done=Output(UInt(1)),
        )
        self.elaborate()

    def elaborate(self):
        io = self.io
        rst = Register(UInt(2), init=0, name="rst")
        rcnt = Register(UInt(4), init=0, name="rcnt")
        got_a = Register(UInt(1), init=0, name="got_a")
        got_w = Register(UInt(1), init=0, name="got_w")
        p = Register(UInt(3), init=P0, name="p")
        xstg = Register(UInt(16), name="xstg", reset=False)
        wstg = Register(UInt(16), name="wstg", reset=False)
        xb = Register(UInt(256), name="xb", reset=False)
        wb = Register(UInt(256), name="wb", reset=False)
        wcnt = Register(UInt(4), init=0, name="wcnt")
        wdone = Register(UInt(1), init=0, name="wdone")
        ph = Register(UInt(4), init=0, name="ph")
        acc = Register(UInt(44), name="acc", reset=False)
        xe = Register(UInt(8), init=0, name="xe")            # the staged X word enters row ring r in this cycle
        we = Register(UInt(2), name="we", reset=False)            # the staged W word enters chunk ring c in this cycle

        # ---- reader ----
        p <<= fit_width(p + 1, UInt(3))
        in_issue = rst == 0
        in_wait = rst == 1
        if KN["AV"]:
            av, wv = io.rda_valid, io.rdw_valid              # (a response comes only while the reader waits)
        else:
            av = in_wait & io.rda_valid
            wv = in_wait & io.rdw_valid
        ws = Register(UInt(1), init=0, name="ws")            # in_wait & slot, one flop
        if kb(0):
            both = (ws & (got_a | io.rda_valid)) & (got_w | io.rdw_valid)
        elif kb(1):
            both = ~(~ws | ~(got_a | io.rda_valid) | ~(got_w | io.rdw_valid))
        else:
            both = ws & ((got_a | io.rda_valid) & (got_w | io.rdw_valid))
        if KN["R1"]:
            rc1r = Register(UInt(4), init=1, name="rc1")     # rcnt + 1
        r15 = Register(UInt(1), init=0, name="r15")          # rcnt == 15
        if KN["W1"]:
            wc1r = Register(UInt(4), init=1, name="wc1")     # wcnt + 1
        w15 = Register(UInt(1), init=0, name="w15")          # wcnt == 15
        rdy = Register(UInt(1), init=0, name="rdy")          # ready
        cmpf = Register(UInt(1), init=0, name="cmpf")        # comp & ~wdone
        p1 = fit_width(p + 1, UInt(3))
        rc1 = rc1r if KN["R1"] else fit_width(rcnt + 1, UInt(4))
        dcn = Register(UInt(3), init=4, name="dcn")          # phi(rcnt) - p: cycles until the slot of pair rcnt
        d_is1 = dcn == 1
        ws <<= ~both & d_is1 & ~rst[1]
        # further copies of the flops behind `both` (each fed back from itself, so they stay apart)
        boths = [both]
        for k_ in range(1, NB + 1):
            ws_ = Register(UInt(1), init=0, name=f"ws{k_}")
            ga_ = Register(UInt(1), init=0, name=f"ga{k_}")
            gw_ = Register(UInt(1), init=0, name=f"gw{k_}")
            b_ = ws_ & (ga_ | io.rda_valid) & (gw_ | io.rdw_valid)
            ws_ <<= ~b_ & d_is1 & ~rst[1]
            ga_ <<= ~b_ & (av | ga_)
            gw_ <<= ~b_ & (wv | gw_)
            boths.append(b_)
        bsel = lambda idx: boths[pick("B", idx, len(boths))]
        dcn <<= mux(bsel(0), cat(~rcnt[0], ~rcnt[0], rcnt[0]), fit_width(dcn - 1, UInt(3)))
        if KN["R1"]:
            rc1r <<= mux(bsel(1), fit_width(rc1 + 1, UInt(4)), rc1)
        r15 <<= mux(bsel(2), rcnt == 14, r15)
        more = bsel(3) & ~r15
        ridx = mux(in_issue, rcnt, rc1)
        io.rda_req <<= in_issue | more
        io.rdw_req <<= in_issue | more
        io.rda_addr <<= ridx
        io.rdw_addr <<= cat(ridx[3], phi(ridx[1:4], ridx[0]))
        rcnt <<= mux(bsel(4), rc1, rcnt)
        rst <<= mux(in_issue, Const(1, UInt(2)), mux(bsel(5) & r15, Const(2, UInt(2)), rst))
        if kb(3):
            got_a <<= mux(both, Const(0, UInt(1)), mux(av, Const(1, UInt(1)), got_a))
            got_w <<= mux(both, Const(0, UInt(1)), mux(wv, Const(1, UInt(1)), got_w))
        else:
            got_a <<= ~both & (av | got_a)
            got_w <<= ~both & (wv | got_w)
        xstg <<= mux(av, io.rda_data, xstg)
        wstg <<= mux(wv, io.rdw_data, wstg)
        xe <<= cat(*[bsel(6) & (rcnt[1:4] == r) for r in range(8)])
        if KN["XE2"]:
            xe2 = Register(UInt(8), init=0, name="xe2")      # a copy for half of the entry stages
            xe2 <<= cat(*[bsel(7) & (rcnt[1:4] == r) for r in range(8)])
        else:
            xe2 = xe
        we <<= cat(bsel(8) & ~rcnt[3], bsel(8) & rcnt[3])
        xparts = []
        for r in range(8):
            el = [xb[32 * r + 4 * i:32 * r + 4 * i + 4] for i in range(8)]
            for i in range(8):
                src = el[(i - 1) % 8]
                if 1 <= i <= 4:
                    t = 4 - i
                    xe_ = xe[r] if i <= 2 else xe2[r]
                    if kb(4):
                        m_ = cat(*[xe_] * 4)
                        xparts.append((xstg[4 * t:4 * t + 4] & m_) | (src & ~m_))
                    else:
                        xparts.append(mux(xe_, xstg[4 * t:4 * t + 4], src))
                else:
                    xparts.append(src)
        xb <<= cat(*xparts)
        wparts = []
        for c in range(2):
            wd = [wb[128 * c + 16 * i:128 * c + 16 * i + 16] for i in range(8)]
            wparts.append(wd[7])
            wparts.append(mux(we[c], wstg, wd[0]))
            for i in range(2, 8):
                wparts.append(wd[i - 1])
        wb <<= cat(*wparts)

        # ---- writer ----
        ready = rdy
        if not KN["DW"]:
            opw = Register(UInt(16), name="opw", reset=False)
        opv = Register(UInt(1), init=0, name="opv")
        full = ph[3]
        p7 = Register(UInt(1), init=1 if P0 == 7 else 0, name="p7")     # p == 7
        p7 <<= p == 6
        run = Register(UInt(1), init=0, name="run")          # a word's fetches are under way: 0 < ph < 8
        st = Register(UInt(1), init=0, name="st")            # ph == 0 and p == 0: a word may start
        fetch = (run | ((st & rdy) & ~wdone)) if kb(7) else (run | (st & rdy & ~wdone))
        fetchC = fetch
        pr = Register(UInt(40), name="pr", reset=False)
        pv = Register(UInt(1), init=0, name="pv")
        wout = Register(UInt(44), name="wout", reset=False)
        if not KN["OA"]:
            oaddr = Register(UInt(4), name="oaddr", reset=False)
        ov = Register(UInt(1), init=0, name="ov")
        fire = ((cmpf & ~ov) | (cmpf & io.wr_ready)) if kb(8) else (cmpf & (~ov | io.wr_ready))
        cmpf <<= full & ~opv & ~wdone & ~fire
        ofire = ov & io.wr_ready

        def fcopy(k_):
            """Another copy of cmpf and ov, fed back from itself: its own fire and hold."""
            c_ = Register(UInt(1), init=0, name=f"cmpf{k_}")
            o_ = Register(UInt(1), init=0, name=f"ov{k_}")
            f_ = c_ & (~o_ | io.wr_ready)
            c_ <<= full & ~opv & ~wdone & ~f_
            o_ <<= mux(f_, Const(1, UInt(1)), mux(o_ & io.wr_ready, Const(0, UInt(1)), o_))
            return f_, o_ & ~io.wr_ready
        hold = ov & ~io.wr_ready                             # the offered word stays
        fires, holdl = [fire], [hold]
        for k_ in range(1, 4 if NHC == 2 else 6):
            f_, h_ = fcopy(k_)
            fires.append(f_); holdl.append(h_)
        fsel = lambda idx: fires[pick("F", idx, len(fires))]
        fire1 = fires[1]
        holds = [holdl[2], holdl[2], holdl[3], holdl[3]] if NHC == 2 else [holdl[2], holdl[4], holdl[3], holdl[5]]
        wc1 = wc1r if KN["W1"] else fit_width(wcnt + 1, UInt(4))
        if KN["W1"]:
            wc1r <<= mux(fsel(0), fit_width(wc1 + 1, UInt(4)), wc1)
        w15 <<= mux(fsel(1), wcnt == 14, w15)
        def rdyf(r2, rc, wc):
            return r2 | (rc[3] & ~wc[3] & (wc[0:3] < rc[1:4]))
        r2n = rst[1] | (bsel(9) & r15)
        bq, fq = bsel(10), fsel(2)
        if kb(9):
            rdy <<= mux(fq, mux(bq, rdyf(r2n, rc1, wc1), rdyf(r2n, rcnt, wc1)),
                        mux(bq, rdyf(r2n, rc1, wcnt), rdyf(r2n, rcnt, wcnt)))
        else:
            rdy <<= mux(bq, mux(fq, rdyf(r2n, rc1, wc1), rdyf(r2n, rc1, wcnt)),
                        mux(fq, rdyf(r2n, rcnt, wc1), rdyf(r2n, rcnt, wcnt)))
        fired = Register(UInt(1), init=1, name="fired")      # the word left acc in the cycle before: preset it
        fired <<= fsel(3) | in_issue                          # (and the first cycle: the registers are not reset)
        fireds = [fired] * 4
        firedp = None
        if NFD >= 2:
            fdb = Register(UInt(1), init=1, name="fdb"); fdb <<= fsel(4) | in_issue
            fireds = [fired, fired, fdb, fdb]
        if NFD == 4:
            fdc = Register(UInt(1), init=1, name="fdc"); fdc <<= fsel(5) | in_issue
            fdd = Register(UInt(1), init=1, name="fdd"); fdd <<= fsel(6) | in_issue
            fireds = [fired, fdc, fdb, fdd]
        # The X element of the next fetch is selected one cycle ahead, from the ring stage before the tap of its
        # row (for the row after this one too, should the word leave in this cycle): the fetch only gates it.
        tapsE = [xb[32 * r + 4 * ((6 - r) % 8):32 * r + 4 * ((6 - r) % 8) + 4] for r in range(8)]
        if KN["RS"]:
            rsel = Register(UInt(8), init=1, name="rsel")    # one-hot of wcnt[0:3]
        else:
            rsel = cat(*[wcnt[0:3] == r for r in range(8)])
        xsA = or_all([tapsE[r] & cat(*[rsel[r]] * 4) for r in range(8)])
        xsB = or_all([tapsE[r] & cat(*[rsel[(r - 1) % 8]] * 4) for r in range(8)])
        if KN["DX"]:
            # the X element of this fetch: the tap of the word's row, selected in the fetch cycle
            tapsD = [xb[32 * r + 4 * ((7 - r) % 8):32 * r + 4 * ((7 - r) % 8) + 4] for r in range(8)]
            xs = or_all([tapsD[r] & cat(*[rsel[r]] * 4) for r in range(8)])
        else:
            xs = Register(UInt(4), name="xs", reset=False)
            fx_ = fsel(7)
            xs <<= mux(fx_, xsB, xsA) if not kb(14) else ((xsB & cat(*[fx_] * 4)) | (xsA & cat(*[~fx_] * 4)))
        fetchB = run | (st & rdy & ~wdone & ~ph[3])           # the same in every state the design reaches
        if KN["XG"] and KN["DX"]:
            # the same, with the fetch in the row select: one level less behind the taps
            xel = or_all([tapsD[r] & cat(*[rsel[r] & fetch] * 4) for r in range(8)])
            xelB = xel if KN["XG"] == 1 else or_all([tapsD[r] & cat(*[rsel[r] & fetchB] * 4) for r in range(8)])
        else:
            xel = xs & cat(*[fetch] * 4)
            xelB = xs & cat(*[fetchB] * 4)
        wrow = mux(wcnt[3], wb[128 + 112:128 + 128], wb[112:128])
        if KN["DW"]:
            # the W word of the operands: one stage after the tap, read from the ring of the word's chunk
            # (the chunk of the word as flops of its own, one per group of columns)
            crs = [Register(UInt(1), init=0, name=f"cr{k_}") for k_ in range(KN["NCR"])]
            opw = cat(*[mux(crs[c_ * KN["NCR"] // 4], wb[128 + 4 * c_:128 + 4 * c_ + 4], wb[4 * c_:4 * c_ + 4]) for c_ in range(4)])
        nfd = None
        if KN["FP"]:
            nfd = Register(UInt(1), init=0, name="nfd")      # ~fired
        prods = []
        els = []
        cys = []
        res = []
        resc = []
        hpos = []
        NWC = 1 + sum(1 for x in SEGS[1:-1] if x >= RB)
        woc = Register(UInt(4 * NWC), name="woc", reset=False)   # carries into the top segments of wout
        NSEG = len(SEGS) - 1
        cy = Register(UInt(4 * (NSEG - 1)), name="cy", reset=False)
        cyr = [cy[(NSEG - 1) * c:(NSEG - 1) * (c + 1)] for c in range(4)]
        # CG: the carry flops take the carries as they are; in the cycle after the preset they are ignored (nkd)
        NKD = KN["CG"]
        nkds = [Register(UInt(1), name=f"nkd{k_}", reset=False) for k_ in range(NKD)]
        KP = KN.get("KP", 0)
        # Booth digits of the X element (zero while no operand is valid): x = d0 + 4 d1, d0 = x0 - 2 x1,
        # d1 = x1 + x2 - 2 x3.  A partial product is ((one & w) | (two & 2w)) ^ neg, 5 bits, its sign inverted
        # in the register (so each valid term adds 16 + 64 too much: the accumulator starts at PRESET), and the +1
        # of a negated digit goes into a free carry slot of the accumulator.
        # the X element is registered in both polarities, zero when none is fetched; each copy serves two columns
        opx = Register(UInt(4), name="opx", reset=False)
        opxn = Register(UInt(4), name="opxn", reset=False)
        opx <<= xel
        opxn <<= ~xel
        if NCOPY == 4:
            opxb = Register(UInt(4), name="opxb", reset=False)
            opxbn = Register(UInt(4), name="opxbn", reset=False)
            opxb <<= xelB
            opxbn <<= ~xelB
        opvn = Register(UInt(1), init=1, name="opvn")        # ~opv
        opvn <<= ~fetch
        nr = Register(UInt(2), name="nr", reset=False)
        nr <<= cat(opx[1], opx[3])
        assert SEGS[1] == 2
        for c in range(4):
            w_ = [opw[4 * c + i_] for i_ in range(4)]
            w5_ = w_ + [w_[3]]
            w2_ = [None] + w_

            cp_ = c if NCOPY == 4 else c // 2
            if cp_ in (0, 2):
                r_ = opx if cp_ == 0 else opxb
                x_ = [r_[i_] for i_ in range(4)]
                nx_ = [~r_[i_] for i_ in range(4)]
                ov_ = opv
            else:
                r_ = opxn if cp_ == 1 else opxbn
                x_ = [~r_[i_] for i_ in range(4)]
                nx_ = [r_[i_] for i_ in range(4)]
                ov_ = ~opvn
            neg0, one0, two0 = x_[1], x_[0], x_[1] & nx_[0]
            neg1, one1 = x_[3], x_[1] ^ x_[2]
            if kb(11):
                two1 = (x_[3] & nx_[2] & nx_[1]) | (nx_[3] & x_[2] & x_[1])
            else:
                two1 = (x_[3] ^ x_[2]) & ~(x_[2] ^ x_[1])

            def pp(one, two, neg, nz, pf):
                o = []
                for i_ in range(5):
                    if pf == 0:
                        t_ = one & w5_[i_]
                        if w2_[i_] is not None:
                            t_ = (t_ | (two & w2_[i_])) if not kb(12) else ~(~t_ & ~(two & w2_[i_]))
                        o.append(t_ ^ neg)
                    else:
                        # one and two exclude each other: the row is nz & (one ? w : 2w), nz = one | two
                        s_ = mux(one, w5_[i_], w2_[i_]) if w2_[i_] is not None else (one & w5_[i_])
                        if pf == 1:
                            o.append(((nz & s_) if w2_[i_] is not None else s_) ^ neg)
                        else:
                            o.append(mux(nz, s_ ^ neg, neg) if w2_[i_] is not None else (s_ ^ neg))
                return o[0:4] + [~o[4] & ov_]
            nz0 = x_[0] | x_[1]
            nz1 = (x_[1] ^ x_[2]) | (x_[3] ^ x_[2])
            PF = KN["PF"]
            prods.append(cat(*pp(one0, two0, neg0, nz0, PF % 3)))
            prods.append(cat(*pp(one1, two1, neg1, nz1, PF // 3)))
            a0 = acc[11 * c:11 * c + 11]
            A = [pr[10 * c + i_] for i_ in range(5)]
            Bv = [None, None] + [pr[10 * c + 5 + i_] for i_ in range(5)]
            S, C = [None, None], [None, None, nr[1]]
            for i_ in range(2, 11):
                ops = [a0[i_]] + ([A[i_]] if i_ < len(A) else []) + ([Bv[i_]] if i_ < len(Bv) else [])
                if len(ops) == 3:
                    S.append(ops[0] ^ ops[1] ^ ops[2])
                    if kb(5):
                        C.append((ops[0] & ops[1]) | (ops[2] & (ops[0] | ops[1])))
                    elif kb(6):
                        C.append((ops[0] & ops[1]) | (ops[2] & (ops[0] ^ ops[1])))
                    else:
                        C.append((ops[0] & ops[1]) | (ops[0] & ops[2]) | (ops[1] & ops[2]))
                elif len(ops) == 2:
                    S.append(ops[0] ^ ops[1])
                    C.append(ops[0] & ops[1])
                else:
                    S.append(ops[0])
                    C.append(None)
            parts = []
            couts = []
            fd_ = (~nfd) if (KN["FP"] >> c) & 1 else fireds[c]
            for k_, (lo_, hi_) in enumerate(zip(SEGS[:-1], SEGS[1:])):
                wd = hi_ - lo_
                if k_ == 0:
                    t = fit_width(a0[0:2], UInt(3)) + fit_width(cat(A[0], A[1]), UInt(3)) + fit_width(nr[0], UInt(3))
                else:
                    kq_ = c * NKD // 4
                    cin_ = (cyr[c][k_ - 1] & (~nkds[kq_] if (KP >> kq_) & 1 else nkds[kq_])) if NKD else cyr[c][k_ - 1]
                    t = fit_width(cat(*S[lo_:hi_]), UInt(wd + 1)) + fit_width(cin_, UInt(wd + 1))
                    if any(c_ is not None for c_ in C[lo_:hi_]):
                        cs = [c_ if c_ is not None else Const(0, UInt(1)) for c_ in C[lo_:hi_]]
                        t = t + fit_width(cat(*cs), UInt(wd + 1))
                t = fit_width(t, UInt(wd + 1))
                for b_ in range(wd):
                    g_ = (KN["G"] >> (2 * c)) & 3
                    pb_ = (PRESET >> (lo_ + b_)) & 1
                    if g_ == 0:
                        parts.append((t[b_] | fd_) if pb_ else (t[b_] & ~fd_))
                    elif g_ == 1:
                        parts.append(mux(fd_, Const(pb_, UInt(1)), t[b_]))
                    elif g_ == 2:
                        parts.append(~(~t[b_] & ~fd_) if pb_ else ~(~t[b_] | fd_))
                    else:
                        parts.append((t[b_] | fd_) if pb_ else ~(~t[b_] | fd_))
                if k_ < NSEG - 1:
                    couts.append(t[wd] if NKD else (t[wd] & ~fd_))
            els.append(cat(*parts))
            cys.append(cat(*couts))
            # the word that goes to the output stage: the carries below bit RB added in, the rest at the port
            lowc = [(SEGS[k_ + 1], cyr[c][k_]) for k_ in range(NSEG - 1) if SEGS[k_ + 1] < RB]
            hic = [(SEGS[k_ + 1], cyr[c][k_]) for k_ in range(NSEG - 1) if SEGS[k_ + 1] >= RB]
            m_ = fit_width(a0[0:RB], UInt(RB + 1))
            for pos_, cb_ in lowc:
                m_ = fit_width(m_ + cat(Const(0, UInt(pos_)), cb_), UInt(RB + 1))
            res.append(cat(m_[0:RB], a0[RB:11]))
            resc.append(cat(m_[RB], *[cb_ for _, cb_ in hic]))
            hpos.append([RB] + [pos_ for pos_, _ in hic])
        io.wr_valid <<= ov
        if KN["OA"]:
            wm1 = fit_width(wcnt - 1, UInt(4))               # the offered word is the one before wcnt
            io.wr_addr <<= cat(wm1[3], wm1[0:3])
        else:
            io.wr_addr <<= oaddr
        outs = []
        for c_ in range(4):
            h_ = wout[11 * c_ + RB:11 * c_ + 11]
            for q_, pos_ in enumerate(hpos[c_]):
                if pos_ == RB:
                    h_ = fit_width(h_ + fit_width(woc[NWC * c_ + q_], UInt(11 - RB)), UInt(11 - RB))
                else:
                    h_ = fit_width(h_ + cat(Const(0, UInt(pos_ - RB)), woc[NWC * c_ + q_]), UInt(11 - RB))
            outs.append(cat(wout[11 * c_:11 * c_ + RB], h_))
        io.wr_data <<= cat(*outs)
        io.done <<= wdone & ~ov
        if kb(13) and NHC == 2:
            woc <<= cat(mux(holds[0], woc[0:2 * NWC], cat(*resc[0:2])), mux(holds[2], woc[2 * NWC:4 * NWC], cat(*resc[2:4])))
            wout <<= cat(mux(holds[0], wout[0:22], cat(*res[0:2])), mux(holds[2], wout[22:44], cat(*res[2:4])))
        else:
            hs_ = holds
            woc <<= cat(*[mux(hs_[c_], woc[NWC * c_:NWC * c_ + NWC], resc[c_]) for c_ in range(4)])
            wout <<= cat(*[mux(hs_[c_], wout[11 * c_:11 * c_ + 11], res[c_]) for c_ in range(4)])
        if not KN["OA"]:
            oaddr <<= mux(holdl[pick('F', 8, len(holdl))], oaddr, cat(wcnt[3], wcnt[0:3]))
        ov <<= mux(fire, Const(1, UInt(1)), mux(ofire, Const(0, UInt(1)), ov))
        if not KN["DW"]:
            opw <<= wrow
        opv <<= fetch
        pr <<= cat(*prods)
        pv <<= opv
        cy <<= cat(*cys)
        for k_, nk_ in enumerate(nkds):
            nk_ <<= fireds[k_ * 4 // NKD] if (KP >> k_) & 1 else ~fireds[k_ * 4 // NKD]
        acc <<= cat(*els)
        if KN["FP"]:
            nfd <<= ~(fsel(3) | in_issue)
        if KN["RS"]:
            rsel <<= mux(fsel(9), cat(rsel[7], rsel[0:7]), rsel)
        fp_, fs_ = fsel(10), fsel(11)
        if kb(15):
            ph <<= cat(p1 & cat(*[fetchC] * 3), ~fp_ & (ph[3] | (run & p7)))
        else:
            ph <<= cat(p1 & cat(*[fetchC] * 3), ~fp_ & (ph[3] | (fetchC & p7)))
        run <<= fetchC & ~p7
        st <<= ((((ph == 0) & ~fetchC) | fs_) & p7) if not kb(16) else mux(fs_, p7, (ph == 0) & ~fetchC & p7)
        wcnt <<= mux(fsel(12), wc1, wcnt)
        if KN["DW"]:
            for k_, cr_ in enumerate(crs):
                cr_ <<= mux(fires[(pick('F', 12, 4) + k_) % len(fires)], wc1[3], wcnt[3])
        wdone <<= mux(fsel(13) & w15, Const(1, UInt(1)), wdone)


def build():
    return AccelRing().to_netlist(MODULE, with_clock=True, with_reset=True)


if __name__ == "__main__":
    build().to_verilog_file("design.v")
