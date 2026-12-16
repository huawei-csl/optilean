"""accel_core, ring storage, four X row rings, one hold register per channel and a short-path engine.

W lives in 2 chunk rings of 8 words (free-running shift rings of period 8). X lives in only 4 row rings of 8
elements: the rows are requested in the order 0..7, 0..2, the i-th of them into ring i mod 4 (and then the first
word of row 3 once more: there is no request count, this word is never used and stays in the hold register, which
ends the requests). A ring is given to the next row when the engine has taken all 8 positions of the last Y word
that needs the old row (rows 0..2 after their first chunk, rows 3..6 after both chunks). The first word of row 7
waits in the hold register until row 3 is done, and rows 0..2 are read a second time for the second chunk, while
the writes of rows 3..7 are under way.

Both read channels have one hold register and at most one request outstanding (the credit limit is 2): the next
word is requested in the cycle before the held (or just arriving) word enters its ring, so it cannot arrive before
the hold register is read. With one response every 20 cycles (BoundedFair 20, as late as allowed)
- an X word (4 elements, entering at the ring stages 4..7 in one cycle) enters in the cycle after it arrives: the
  two words of a row are 4 ring slots apart, and 20 = 4 (mod 8);
- a W word enters in the cycle after it arrives or one cycle later: the words of a chunk go to ring slots 4 or 5
  apart (see the W section), which are 8 distinct slots. The last W word is 6 cycles later than with two requests
  outstanding and two hold registers.
The first word of an X row also waits until its ring is free.

Ring phase: W row k and X element k are in the same ring slot.

Engine: for the Y word (r, J) it takes every ring position once, in any order, as soon as the W slot at the tap is
valid and row r is complete in its ring. A W slot is valid when its chunk is complete; in chunk 1 also when only
the last word is missing and it is not that word's slot, so a word whose last W word arrives late is precomputed.
Pipeline: operands | radix-4 partial products | product | accumulate in three segments with the carries saved.
Y order (Y_ORDER): (r,0) r=0..6, (3,1), (4,1), (7,0), (5,1), (6,1), (7,1), (r,1) r=0..2.

Reset: only `first` (and its copies) and the X address counter have the asynchronous reset; every other control
register is loaded with its start value in the first cycle after reset (`first` high), during which the outputs
wr_valid and done are held low.
"""
from __future__ import annotations

from spire import Bool, Component, IORecord, Input, Output, UInt
from spire.control_structures import else_, if_
from spire.expr import Const, Register, SInt, cat, fit_width, mux, reinterpret

MODULE = "accel_core"
# the Y words in order: (row, chunk, the row's ring is given to the next row afterwards)
Y_ORDER = [(0, 0, 1), (1, 0, 1), (2, 0, 1), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (3, 1, 1),
           (4, 1, 1), (7, 0, 0), (5, 1, 1), (6, 1, 1), (7, 1, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0)]
N, WD, WA = 4, 4, 11
GROUP_BITS = 13
SHUFFLE_SEED = 476
W_SLOT0 = 3                                                # ring slot of the first W word
X_PH = 3                                                   # ring phase of the first word of an X row


def io_record() -> IORecord:
    return IORecord(
        rda_req=Output(UInt(1)), rda_addr=Output(UInt(4)), rda_valid=Input(UInt(1)), rda_data=Input(UInt(16)),
        rdw_req=Output(UInt(1)), rdw_addr=Output(UInt(4)), rdw_valid=Input(UInt(1)), rdw_data=Input(UInt(16)),
        wr_valid=Output(UInt(1)), wr_addr=Output(UInt(4)), wr_data=Output(UInt(44)),
        wr_ready=Input(UInt(1)),
        done=Output(UInt(1)),
    )


def muxn(sel, items):
    """Balanced mux tree: items[sel]; len(items) a power of two, sel LSB first."""
    items = list(items)
    b = 0
    while len(items) > 1:
        items = [mux(sel[b], items[i + 1], items[i]) for i in range(0, len(items), 2)]
        b += 1
    return items[0]


class Accel(Component):
    def __init__(self):
        self.io = io_record()
        self.elaborate()

    def elaborate(self):
        io = self.io
        inc = lambda e, w: fit_width(e + 1, UInt(w))
        ctl = []                                               # (register, start value), loaded while `first`

        def creg(typ, name, init=0):
            reg = Register(typ, name=name, reset=False)
            ctl.append((reg, init))
            return reg

        first = Register(Bool(), init=1, name="first")         # the first cycle after reset
        first <<= 0
        # pn1 (not a register): the ring slot index entering the rings in the next cycle; pn2 = pn1 + 1
        pn2 = creg(UInt(3), "pn2", 1)
        pn2 <<= inc(pn2, 3)

        def channel(tag, req, valid, total=16):
            iss = Register(UInt(5), init=0, name=f"{tag}_iss")     # requests issued
            # words outstanding or held, 0..2, as a thermometer code: pend[0] at least one, pend[1] two
            pend = [Register(Bool(), init=0, name=f"{tag}_pend{i}") for i in range(2)]
            rp = creg(Bool(), f"{tag}_rp")                         # hold register of the next response
            hv = [creg(Bool(), f"{tag}_hv{p}") for p in range(2)]
            hold = [Register(UInt(16), name=f"{tag}_hold{p}", reset=False) for p in range(2)]
            v = valid == 1
            if total == 16:
                rq = (iss[4] == 0) & ~pend[1]
            else:
                # No request count: the address goes round (rows 0..7, 0..2, then row 3 again). The two words of that
                # last row are never used: its ring is never freed again, so they stay in the hold registers, and with
                # two words held no further request is issued.
                rq = Register(Bool(), init=1, name=f"{tag}_rqr")      # ~pend[1], as a register
                # the address counter in two parts, with the carry between them as a register
                lo = Register(UInt(3), init=0, name=f"{tag}_isl")
                hi = Register(Bool(), init=0, name=f"{tag}_ish")
                c7 = Register(Bool(), init=0, name=f"{tag}_c7")       # lo == 7
                self.x_c7 = c7
                req <<= rq
                with if_(rq):
                    lo <<= inc(lo, 3)
                    c7 <<= lo == 6
                with if_(rq & c7):
                    hi <<= ~hi
                return cat(lo, hi), pend, rp, hv, hold, v, rq
            req <<= rq
            with if_(rq):
                iss <<= inc(iss, 5)
            return iss, pend, rp, hv, hold, v, rq

        def receive(tag, rp, hv, hold, v, data, clear):
            # hold p follows the data bus while it is free and next in turn (a registered load enable): it holds the
            # response from the cycle its valid bit is set
            for p in range(2):
                if clear is None:                              # (X: its hold registers also shift)
                    with if_(v & (rp == p)):
                        hold[p] <<= data
                    continue
                ldp = Register(Bool(), name=f"{tag}_ldp{p}", reset=False)
                hv_n = (v & (rp == p)) | (hv[p] & ~clear[p])
                ldp <<= ((rp ^ v) == p) & ~hv_n
                with if_(ldp):
                    hold[p] <<= data
            with if_(v):
                rp <<= ~rp
                for p in range(2):
                    with if_(rp == p):
                        hv[p] <<= 1

        # ---- W: 2 chunk rings of 8 words; one request outstanding and one hold register ----
        # The word after the one in the hold register is requested in the cycle before that one enters its ring, so it
        # cannot arrive before the hold register is read. Word n of a chunk goes to a ring slot 4 or 5 after the slot
        # of the word before it (4 after an even word and after the last of a chunk, else 5): with a response every 20
        # cycles a word enters in the cycle after it arrives, or one later, and the 8 slots of a chunk are distinct.
        w_v = io.rdw_valid == 1
        w_c3 = creg(UInt(3), "w_c3")                           # words in the rings: w_c3 of chunk w_J
        w_J = creg(Bool(), "w_J")                              # chunk 0 is complete
        w_all = creg(Bool(), "w_all")                          # both are
        w_slot = creg(UInt(3), "w_slot", W_SLOT0)              # ring slot of the next word to enter
        assert W_SLOT0 == 3                                    # the first word's row, requested in the first cycle
        w_hv = creg(Bool(), "w_hv")                            # the hold register holds a word
        w_do = creg(Bool(), "w_do")                            # it enters its ring in this cycle
        w_m = creg(Bool(), "w_m")                              # its slot comes next: pn1 == w_slot
        w_md = Register(Bool(), name="w_md", reset=False)      # w_m of the cycle before
        w_ld = creg(Bool(), "w_ld", 1)                         # the hold register follows the data bus
        w_hold = Register(UInt(16), name="w_hold", reset=False)

        # the slot after w_slot: + 4, or + 5 after an odd word that is not the 8th of its chunk. The word after the
        # one in the hold register is in W row (slot ^ 4) = w_slot + w_e, in chunk w_J | w_c7.
        w_e = creg(Bool(), "w_e")                              # w_c3 is 1, 3 or 5
        w_nx = cat(w_slot[0] ^ w_e, w_slot[1] ^ (w_slot[0] & w_e), ~(w_slot[2] ^ (w_slot[0] & w_slot[1] & w_e)))   # the next slot
        w_row = w_nx

        w_arm = w_m & (w_hv | w_v)                             # the word held or arriving enters in the next cycle
        w_c7 = w_c3[0] & w_c3[1] & w_c3[2]
        w_l15 = w_J & w_c7                                     # 15 words are in the rings
        io.rdw_req <<= first | (w_arm & ~w_l15)
        io.rdw_addr <<= cat((w_J | w_c7) & ~first, w_row[0:2] | cat(first, first), w_row[2] & ~first)
        w_do <<= w_arm
        w_m <<= pn2 == w_slot
        w_md <<= w_m
        w_hv <<= w_v | (w_hv & ~w_do)
        w_ld <<= (~w_v & (~w_hv | w_do)) | w_arm
        with if_(w_ld):
            w_hold <<= io.rdw_data
        with if_(w_do):
            w_c3 <<= inc(w_c3, 3)
            w_slot <<= w_nx
            w_e <<= ~w_c3[0] & ~(w_c3[1] & w_c3[2])
        with if_(w_do & w_c7):
            w_J <<= 1
            w_all <<= w_J
        wring = [[Register(UInt(16), name=f"wring{j}_{s}", reset=False) for s in range(8)] for j in range(2)]
        wv_in = []
        for j in range(2):
            w_in = Register(Bool(), name=f"w_in{j}", reset=False)   # the held word enters ring j in this cycle
            w_in <<= w_arm & (w_J == j)
            kp = Register(Bool(), name=f"w_kp{j}", reset=False)   # no word enters ring j
            kp <<= ~(w_arm & (w_J == j))
            for s in range(7):
                wring[j][s] <<= wring[j][s + 1]
            wring[j][7] <<= (cat(*[w_in] * 16) & w_hold) | (cat(*[kp] * 16) & wring[j][0])
            # the slot at the tap in the next cycle is valid: the chunk is complete, or (chunk 1) all but its last word
            # are there and this is not the last word's slot, or that word enters now
            if j == 0:
                wv_in.append(w_J)
            else:
                wv_in.append(w_all | (w_l15 & ~w_md) | w_in)

        # ---- X: 4 row rings of 8 elements; rows 0..7 then 0..3 again, row i in ring i mod 4 ----
        # One request outstanding and one hold register, like W. A word (4 elements) enters its ring in one cycle, at
        # the stages 4..7, when its 4 slots are there; the two words of a row are 4 slots apart, so with a response
        # every 20 cycles each word enters in the cycle after it arrives. The first word of a row also waits until its
        # ring is free. The next word is requested in the cycle before the held (or arriving) word enters.
        wi = creg(UInt(5), "wi")                               # Y words handed to the output register
        rsel = [Register(Bool(), name=f"rsel{q}", reset=False) for q in range(4)]
        relp = creg(Bool(), "relp")                            # the engine has taken all of its row (one cycle)
        relok = Register(Bool(), name="relok", reset=False)    # the row in work is not used again
        rel = relp & relok                                     # free its slot
        x_v = io.rda_valid == 1
        x_lo = Register(UInt(3), init=0, name="x_isl")         # address of the next request, in two parts
        x_hi = Register(Bool(), init=0, name="x_ish")
        x_c7 = Register(Bool(), init=0, name="x_c7")           # x_lo == 7
        ctl.append((x_lo, 1))                                  # (word 0 is requested in the first cycle)
        x_hv = creg(Bool(), "x_hv")                            # the hold register holds a word
        x_ld = creg(Bool(), "x_ld", 1)                         # it follows the data bus
        x_do = creg(Bool(), "x_do")                            # the held word enters its ring in this cycle
        x_mok = creg(Bool(), "x_mok")                          # its slots come next and (first word) its ring is free
        x_wr = creg(Bool(), "x_wr")                            # x_do with the second word: the row is complete
        x_rcs = Register(Bool(), name="x_rcs", reset=False)    # the ring that is filled next is the engine's, to be freed
        x_cs = [creg(Bool(), f"x_cs{q}", int(q == 0)) for q in range(4)]    # ring of the row being filled (one-hot)
        x_comp = [creg(Bool(), f"x_comp{q}") for q in range(4)]   # ring q holds a complete row
        x_hold = Register(UInt(16), name="x_hold", reset=False)
        x_hf = ~x_lo[0]                                        # the next word to enter is the second of its row
        x_arm = x_mok & (x_hv | x_v)
        io.rda_req <<= first | x_arm
        io.rda_addr <<= cat(x_lo, x_hi)
        x_do <<= x_arm
        x_hv <<= x_v | (x_hv & ~x_do)
        x_ld <<= (~x_v & (~x_hv | x_do)) | x_arm
        with if_(x_ld):
            x_hold <<= io.rda_data
        gfree = x_cs[0] & ~x_comp[0]
        for q in range(1, 4):
            gfree = gfree | (x_cs[q] & ~x_comp[q])
        rcs = x_cs[0] & rsel[0]
        for q in range(1, 4):
            rcs = rcs | (x_cs[q] & rsel[q])
        x_rcs <<= rcs & relok
        # (the ring also counts as free in the cycle the engine frees it)
        x_mok <<= (pn2[0:2] == (X_PH & 3)) & ((pn2[2] ^ x_hf) == (X_PH >> 2)) & (x_hf | gfree | (relp & x_rcs))
        x_wr <<= x_arm & x_hf
        x_wrap = x_wr
        with if_(x_do):
            x_lo <<= inc(x_lo, 3)
            x_c7 <<= x_lo == 6
        with if_(x_do & x_c7):
            x_hi <<= ~x_hi
        self.x_c7 = x_c7
        xring = [[Register(UInt(4), name=f"xring{q}_{s}", reset=False) for s in range(8)] for q in range(4)]
        for q in range(4):
            x_cs[q] <<= mux(x_wrap, x_cs[(q - 1) % 4], x_cs[q])
            x_comp[q] <<= (x_comp[q] & ~(rel & rsel[q])) | (x_arm & x_hf & x_cs[q])   # (set one cycle before the word is in)
            x_in = Register(Bool(), name=f"x_in{q}", reset=False)   # the held word enters ring q in this cycle
            x_in <<= x_arm & x_cs[q]
            x_kp = Register(Bool(), name=f"x_kpr{q}", reset=False)
            x_kp <<= ~(x_arm & x_cs[q])
            m_in = cat(*[x_in] * 4)
            m_kp = cat(*[x_kp] * 4)
            for s in range(4):
                xring[q][s] <<= xring[q][s + 1]
            for i in range(4):
                xring[q][4 + i] <<= (m_in & x_hold[4 * i:4 * i + 4]) | (m_kp & xring[q][(5 + i) % 8])

        # ---- engine ----
        r = Register(UInt(3), name="r", reset=False)           # Y word (r, J) in work, decoded from wi
        J = Register(Bool(), name="J", reset=False)
        fin = wi[4] == 1
        r_d = muxn(wi[0:4], [Const(v[0], UInt(3)) for v in Y_ORDER])
        J_d = muxn(wi[0:4], [Const(v[1], Bool()) for v in Y_ORDER])
        relok <<= muxn(wi[0:4], [Const(v[2], Bool()) for v in Y_ORDER])
        r <<= r_d
        J <<= J_d
        for q in range(4):
            rsel[q] <<= r[0:2] == q
        tk = [Register(Bool(), name=f"tk{s}", reset=False) for s in range(8)]   # ring positions already taken
        rowc = creg(Bool(), "rowc")                            # row r is complete in its ring
        accdone = creg(Bool(), "accdone")
        xfer_d = creg(Bool(), "xfer_d")
        xfer_d2 = creg(Bool(), "xfer_d2")
        clr = [creg(Bool(), f"clr{i}", 1) for i in range(5)]   # xfer_d, and the cycle after `first`
        vp = [creg(Bool(), f"vp{i}") for i in range(4)]
        wr = Register(UInt(N * WD), name="wr", reset=False)
        lo = [Register(UInt(6), name=f"lo{j}", reset=False) for j in range(N)]
        hi = [Register(UInt(6), name=f"hi{j}", reset=False) for j in range(N)]
        pr = [Register(UInt(8), name=f"pr{j}", reset=False) for j in range(N)]
        acc = [Register(UInt(WA), name=f"acc{j}", reset=False) for j in range(N)]
        c6 = [Register(Bool(), name=f"c6_{j}", reset=False) for j in range(N)]
        c8 = [Register(Bool(), name=f"c8_{j}", reset=False) for j in range(N)]
        o_addr = Register(UInt(4), name="o_addr", reset=False)  # (J, r) of the word in the output register ...
        o_valid = creg(Bool(), "o_valid")

        wr_fire = o_valid & (io.wr_ready == 1)
        ofree = ~o_valid | wr_fire
        xfer = accdone & ofree
        # copies of accdone and o_valid, two per output element
        ov = [creg(Bool(), f"ov{i}") for i in range(N)]
        xf = [~ov[i] | (io.wr_ready == 1) for i in range(N)]
        xfer_d <<= xfer
        xfer_d2 <<= xfer_d
        # the same function five times, kept apart by terms that are never true: accdone is low in the two cycles
        # after a transfer, two transfers are never adjacent, and no MAC step is taken in the cycle of a transfer
        # also in the four cycles after `first`: what the pipeline held or took in before then is cleared again
        fd = [Register(Bool(), name=f"first_d{i}", reset=False) for i in range(3)]
        fd[0] <<= first
        fd[1] <<= fd[0] & ~first
        fd[2] <<= fd[1] & ~first
        first_d = fd[0] | fd[1] | fd[2]
        for j in range(N):
            clr[j] <<= (accdone & xf[j]) | first_d
        clr[4] <<= xfer | first_d | (xfer_d & vp[0])

        # the valid bit at the tap of ring J, selected one stage earlier (J is stable whenever rowc is high)
        wvt = Register(Bool(), name="wvt", reset=False)
        wvt <<= mux(J, wv_in[1], wv_in[0])
        go = ~fin & rowc & wvt & ~tk[7]
        for s in range(6):
            tk[s] <<= tk[s + 1] & ~clr[4]
        tk[6] <<= (tk[7] | go) & ~clr[4]
        tk[7] <<= tk[0] & ~clr[4]
        all_tk = tk[0] & tk[1] & tk[2] & tk[3] & tk[4] & tk[5] & tk[6] & tk[7]
        # accready: all taken and the pipeline empty in the next cycle (unless a transfer happens in this one)
        accready = [creg(Bool(), f"accready{i}") for i in range(1)]
        all_tk_r = Register(Bool(), name="all_tk_r", reset=False)
        all_tk_r <<= all_tk & ~clr[4]
        accready[0] <<= all_tk_r & ~clr[4] & ~vp[0] & ~vp[1] & ~vp[2] & ~accdone
        accdone <<= mux(accdone, o_valid & ~(io.wr_ready == 1), accready[0])
        never = [xfer_d & accdone, xfer_d2 & accdone, xfer_d & xfer_d2, xfer_d & vp[0]]   # (see clr)
        never8 = never + [never[i] | never[(i + 1) % 4] for i in range(4)]
        blk = creg(Bool(), "blk")                              # one of the three cycles after a transfer
        blk <<= xfer | xfer_d | xfer_d2
        rsum = Const(0, Bool())
        for q in range(4):
            rsum = rsum | (rsel[q] & x_comp[q])
        relp <<= all_tk & ~all_tk_r
        rowc <<= rsum & ~xfer & ~blk
        vp[0] <<= go
        for i in range(3):
            vp[i + 1] <<= vp[i]

        xm = mux(rsel[0], xring[0][7], Const(0, UInt(WD)))
        for q in range(1, 4):
            xm = xm | mux(rsel[q], xring[q][7], Const(0, UInt(WD)))
        zx = Const(0, UInt(WD))                                # x = 0 without a MAC step: the product is 0
        xc = [Register(UInt(WD), name=f"xr{j}", reset=False) for j in range(N)]    # one copy per element
        xc[0] <<= mux(go, xm, zx)
        xc[1] <<= ~mux(go, xm, zx)
        xc[2] <<= mux(go | never[0], xm, zx)
        xc[3] <<= ~mux(go | never[1], xm, zx)
        xcs = [xc[0], ~xc[1], xc[2], ~xc[3]]
        w_lo = mux(J, wring[1][7][0:8], wring[0][7][0:8])
        w_hi = mux(J, wring[1][7][8:16], wring[0][7][8:16])
        # the elements with a complemented x copy get a complemented w as well (no inverter in front of the rows)
        wr <<= cat(w_lo[0:4], ~w_lo[4:8], w_hi[0:4], ~w_hi[4:8])
        for j in range(N):
            xx = xcs[j]
            wb = wr[4 * j:4 * j + 4] if j % 2 == 0 else ~wr[4 * j:4 * j + 4]
            # Baugh-Wooley rows (all non-negative)
            rows = [cat(xx[i] & wb[0], xx[i] & wb[1], xx[i] & wb[2], ~(xx[i] & wb[3])) for i in range(3)]
            rows.append(cat(~(xx[3] & wb[0]), ~(xx[3] & wb[1]), ~(xx[3] & wb[2]), xx[3] & wb[3]))
            # row + 2*row: bits 0..3 and the carry into bit 4 in lo/hi[0:5], the top row bit in [5]
            lo[j] <<= cat(fit_width(rows[0] + cat(Const(0, UInt(1)), rows[1][0:3]), UInt(5)), rows[1][3])
            hi[j] <<= cat(fit_width(rows[2] + cat(Const(0, UInt(1)), rows[3][0:3]), UInt(5)), rows[3][3])
            # with the Baugh-Wooley constant -112 = 16 + 4*32 (mod 256): +16 in lo, +32 (mod 64) in hi
            lo6 = cat(lo[j][0:4], ~(lo[j][4] ^ lo[j][5]), lo[j][4] | lo[j][5])    # with the +16
            hi6 = cat(hi[j][0:4], hi[j][4] ^ hi[j][5], ~(hi[j][4] & hi[j][5]))
            p_l3 = lo6[2:5] + hi6[0:3]                         # product = lo + 4*hi: bits 2..4 and the carry into bit 5
            a3, b3, c3 = lo6[5], hi6[3], p_l3[3]
            nv = blk & vp[0]                                   # never true
            s3 = mux(c3, ~(a3 ^ b3) | nv, (a3 ^ b3) & ~nv)
            c4s = mux(c3, (a3 | b3) | nv, (a3 & b3) & ~nv)
            p_hi = cat(p_l3[0:3], s3, c4s)
            p_top = hi6[4:6] + p_hi[4]
            prl = Register(UInt(4), name=f"prl{j}", reset=False)
            prc = Register(UInt(3), name=f"prc{j}", reset=False)
            prl <<= p_hi[0:4]                                  # product bits 2..5
            prc <<= cat(p_hi[4], hi[j][4] ^ hi[j][5], hi[j][4] & hi[j][5] & vp[1])
            p6 = prc[0] ^ prc[1]
            # bit 7 complemented (the product plus 128), only for a MAC step: 8 steps add 1024, and so does the clear
            p7u = prc[2] | (prc[1] & prc[0] & vp[2])
            t0 = acc[j][0:4] + cat(lo[j][0:2], prl[0:2])       # bits 0, 1 of the next product, 2, 3 of this one
            t1 = acc[j][4:8] + cat(prl[2:4], p6, p7u) + c6[j]
            t2 = acc[j][8:11] + c8[j]
            with if_(clr[j]):
                acc[j] <<= 1024
            with else_():
                acc[j] <<= cat(t0[0:4], t1[0:4], t2[0:3])
            c6[j] <<= t0[4] & ~clr[j]
            c8[j] <<= t1[4] & ~clr[j]

        with if_(wr_fire):
            o_valid <<= 0
        o_lo = [Register(UInt(6), name=f"o_lo{j}", reset=False) for j in range(N)]
        o_hi = [Register(UInt(5), name=f"o_hi{j}", reset=False) for j in range(N)]
        for j in range(N):
            with if_(xf[j]):
                o_lo[j] <<= acc[j][0:6]
            with if_(xf[j]):
                o_hi[j] <<= acc[j][6:11]
        o_el = [cat(o_lo[j], o_hi[j]) for j in range(N)]
        with if_(xfer_d2):                                     # ... saved before they move on to the next word
            o_addr <<= cat(J, r)
        with if_(xfer):
            o_valid <<= 1
        for i in range(N):
            ov[i] <<= mux(xfer, Const(1, Bool()), mux(wr_fire, Const(0, Bool()), o_valid)) | never8[i]
        with if_(xfer_d):
            wi <<= inc(wi, 5)

        io.wr_valid <<= o_valid & ~first
        asel = Register(Bool(), name="asel", reset=False)      # xfer_d | xfer_d2
        asel <<= xfer | xfer_d
        io.wr_addr <<= mux(asel, cat(J, r), o_addr)
        io.wr_data <<= cat(*o_el)
        io.done <<= fin & ~o_valid & ~first

        # ---- the first cycle: start values of the control registers (copies of `first` to share the load) ----
        zero_then = [x_lo[0] | x_hi, x_c7, x_lo[1] | x_hi, x_hi, x_lo[2] | x_c7, x_lo[0] | x_c7, x_lo[0] | x_lo[2], x_lo[2], x_lo[1] | x_c7, x_lo[1], x_lo[0] | x_lo[1], x_lo[0]]   # all 0 in cycle 1
        import random as _rnd
        if SHUFFLE_SEED:
            _rnd.Random(SHUFFLE_SEED).shuffle(ctl)         # which control registers share a copy of `first`
        groups, cur, bits = [], [], 0
        for reg, init in ctl:
            cur.append((reg, init))
            bits += reg.typ.width
            if bits >= GROUP_BITS:
                groups.append(cur)
                cur, bits = [], 0
        groups.append(cur)
        assert len(groups) <= len(zero_then), len(groups)
        for i, grp in enumerate(groups):
            fc = Register(Bool(), init=1, name=f"first{i}")
            fc <<= first & zero_then[i]
            with if_(fc):
                for reg, init in grp:
                    reg <<= init


def build():
    return Accel().to_netlist(MODULE, with_clock=True, with_reset=True)


if __name__ == "__main__":
    build().to_verilog_file("design.v")
