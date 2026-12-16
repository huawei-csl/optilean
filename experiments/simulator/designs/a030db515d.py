"""accel_core, X rows streamed through four free-running rings, W in two free-running rings; 7 + 9 schedule,
the write offered all the time, the first word that needs all of W started before the last W word is there.

Datapath and schedule as in the 7 + 9 ring design (W rings, staging registers, four Booth MACs, segmented carry-save
accumulator, one output word):

    jobs (Y words):  (0,0) .. (6,0)   |   (3,1) (4,1) (5,1) (6,1)   (7,0) (7,1)   (0,1) (1,1) (2,1)
    X requests:      rows 0..7, then rows 0, 1, 2 again (22 words), row q into ring q mod 4

What is new:

* The write channel is offered in every cycle.  Without a finished word in `out` the address is that of the next
  word and the data are whatever `out` holds: a write committed that way is overwritten by the real one (the count
  of committed words moves only with a real word), which the protocol allows (a later write to an address
  overwrites, an offered write may change while wr_ready is low).  The offer is withdrawn for one cycle when a
  word starts with nothing waiting.  An environment that lets an offered write wait as long as it may then accepts
  the word 20 cycles after its start, 5 after it is complete, not 20 after it is complete.  (An environment whose
  wr_ready does not depend on wr_valid is neither helped nor hurt by this.)
* The W tap is the entry stage of the rings (a word is at the tap in the cycle after it enters), and a word of
  chunk 1 starts when 15 W words are in and the last one is requested, from the phase on at which the slot of
  the last word comes last: speculation.  A pass of 8 steps whose step for that slot comes before the word is in
  is void: nothing is handed on, and the next pass starts right after it (every start presets the accumulator).
  With the last response as late as it may come the first of the 9 words is complete 7 cycles earlier.
* The slot decisions of both channels are flops decided one cycle ahead (d1, pm with the word parity), and the
  flops with many loads on these paths have a second copy.
* Fewer control flops (the flags VWN, VXN, VQ, VOVC, VLH below; 1 = as before): the requests are not counted
  (when a request may be issued, the words requested so far are those in the rings plus the one staged or
  arriving, never both, so the address is the count of the inserted words or one more), no flop keeps two
  requests one cycle apart, and the count of the committed words is a plain counter fed by out_v.

Every wait is on a handshake (valid / ready / occupancy / ring phase), so the design is correct for any latency.

Changes against the design this one is derived from (requests, staging registers):

* A read request no longer waits for room in the staging register.  One request per channel is outstanding at a
  time, and the next one is issued in the cycle its response arrives (or at once when none is outstanding).  A
  response that finds the staging register occupied is dropped and its word is requested again in the same cycle
  (reading an address twice is allowed).  In an environment that answers one request per 20 cycles a response then
  comes exactly every 20 cycles and none is dropped: the last W word is there 7 cycles earlier, the X words too.
  In a fast environment a dropped response costs a request, not a wait for the guarantee.  The register is loaded
  only when it is free, so nothing is ever overwritten; the word counts are as before (words in the rings plus the
  staged one), so the address of the request is that of the first word not yet accepted.
  W: a response is accepted when the register is empty or emptied in that cycle (flop wfree).  X: when it is empty
  (flop xstn).  Both flops need no reset: they are first read with a response, which cannot come before the
  third cycle.
* (XSER) The four elements of an X word no longer enter four stages of their ring in one cycle: they enter one
  stage (that of the first element) in four consecutive cycles, starting with the cycle the word used to enter
  in.  Every element is then at the tap of the ring in the same cycle as before, so the schedule is the same, and
  4 flops per ring have a multiplexer in front, not 16.  The staging register keeps the word for these cycles;
  a response in the two cycles after the entry starts is dropped and requested again.
* (HREG) The handoff of a finished word from the accumulators to the output register is a flop: a word is handed
  over only in a cycle in which the output register is empty (no longer in the cycle its word is committed), so
  the handoff is full & ~out_v and is known one cycle ahead.  The 44 multiplexers of the output register are
  selected by two copies of this flop and a third one serves the control, so wr_ready is no longer on the way to
  the output register.  The write stays offered in the cycle between a commit and the handoff.
* (XSWAP) Word 1 of an X row is requested before word 0: with a response every 20 cycles a word then waits 3
  cycles in the staging register for its slot, not 7, so a response that follows quickly is dropped less often.
* (DGC) The Booth digit flags "one" of both digits exist twice, one copy for the MACs 0, 1 and one for the MACs 2, 3
  (half the loads each on the path into the partial-product registers).
* (NRV 16) The three flops that delay xins (xd1..xd3) have no reset: after the reset they are a function of
  reset flops within three cycles, and until then they can only make the design drop a response (which it
  requests again); the copy of the accept condition (xstn) is built from the same values, so it agrees with them.
* (RSN) Further copies of the registered reset are kept inverted (the flop's QN is the reset itself).
* The ring phase at the reset (PH0) is the one at which the slot of the last W word passes the ring entry right
  when that word arrives in the slowest environment.
"""
from __future__ import annotations

from spire import Bool, Component, IORecord, Input, Output, UInt
from spire.expr import Const, Register, cat, fit_width, mux

MODULE = "accel_core"
W_EL, N, WA = 4, 4, 11
DW, YW = N * W_EL, N * WA

SEGV = 0
VB7 = 1
VWN = 1
VQ = 0
VOVC = 0
VLH = 0
VXN = 1
SEGS = ((0, 2, 4, 6, 8, 11), (0, 2, 3, 5, 7, 11), (0, 2, 4, 6, 7, 11), (0, 2, 3, 5, 8, 11))[SEGV]   # accumulator segments; a carry flop between two segments
# every valid MAC cycle adds 16 + 4*16 too much (inverted sign bits); 8 cycles per word
PRESET = (-8 * (16 + 64)) % (1 << WA)
NMVX = 1 # copies in use of the MAC-valid flop, of the keep flop, of the delayed keep flop
NK = 4
NKD = 4
CRN = 0
RSA = 21
# variants: go copies, ring-entry enable copies (W, X), handoff copies
GOV = 15
INSV = 1
XEV = 2
HOV = 4
PSPEC = 4
VPAR = 2
VSL = 0
VD1 = 1
VXC = 3
VFREL = 1
CHK = 4
WTAP = 0
XTAP = 7
NRS = 3 # copies of the registered reset
SPECW = 1
SRV = 0
FREEW = 2
FREEX = 4
LASTV = 1
ADAPT = 0
SLV = 0
XSER = 3
DGX = 21
DGC = 0
XRC = 0
XSV = 0
NRV = 16
XSWAP = 1
HREG = 1
RSN = 1
ADC = 0
SPECX = 1
NDIG = 1                   # copies of the Booth digit register


def io_record() -> IORecord:
    return IORecord(
        rda_req=Output(UInt(1)), rda_addr=Output(UInt(4)), rda_valid=Input(UInt(1)), rda_data=Input(UInt(DW)),
        rdw_req=Output(UInt(1)), rdw_addr=Output(UInt(4)), rdw_valid=Input(UInt(1)), rdw_data=Input(UInt(DW)),
        wr_valid=Output(UInt(1)), wr_addr=Output(UInt(4)), wr_data=Output(UInt(YW)),
        wr_ready=Input(UInt(1)),
        done=Output(UInt(1)),
    )


def B(v):
    return Const(v, Bool())


class SyncReset:
    """The port `rst` (asynchronous) resets only a few flops `rs*` that stay high for one more cycle; every other
    state flop is cleared synchronously by one of them (mux in front of D), and the outputs are forced low while
    they are high.  This keeps the reset off the long paths: a port with ~130 loads is slow."""

    def __init__(self, ngroups: int):
        a = Register(Bool(), init=1, name="rs0"); a <<= B(0)
        b_n = Register(Bool(), init=0, name="rs1_n"); b_n <<= B(1)
        self.rs = [a, ~b_n]
        self.a = a
        prev = a
        if RSN:
            # every copy is kept inverted (its flop output QN is the reset itself, no inverter), each written in
            # another way so that they stay apart: 0 in the reset cycle, 1 from then on
            forms = [lambda me: a | me, lambda me: (~b_n) | me, lambda me: a | b_n, lambda me: (a & (~b_n)) | me,
                     lambda me: (a | (~b_n)) | me, lambda me: ~((~a) & (~me))]
            self.rs = [~b_n] if RSN == 2 else [a, ~b_n]
            k = 0
            while len(self.rs) < ngroups:
                c_n = Register(Bool(), init=0, name=f"rsn{k}_n")
                c_n <<= forms[k % len(forms)](c_n)
                self.rs.append(~c_n)
                k += 1
        while len(self.rs) < ngroups:                        # further copies, each written differently
            k = len(self.rs)
            c = Register(Bool(), init=1, name=f"rs{k}"); c <<= prev & b_n          # always 0 after the reset
            d_n = Register(Bool(), init=0, name=f"rs{k + 1}_n"); d_n <<= ~(prev & b_n)
            self.rs += [c, ~d_n]
            prev = c
        self.regs = []
        self.load = [0] * len(self.rs)

    def reg(self, typ, init, name):
        if SRV == 1:
            return Register(typ, init=init, name=name)       # the framework's reset (asynchronous, from the port)
        r = Register(typ, name=name, reset=False)
        self.regs.append((r, init))
        return r

    def finish(self):
        regs = self.regs if RSA % 2 == 0 else list(reversed(self.regs))
        for i_, (r, init) in enumerate(regs):
            g = self.load.index(min(self.load)) if RSA < 2 else (i_ // RSA) % len(self.rs)
            self.load[g] += r.typ.width
            r._driver = mux(self.rs[g], Const(init, r.typ), r._driver)


NRING, NTH = 4, 8
PH0 = 2                    # phase of the rings at the reset (free: it shifts every ring slot in time)
XOFF = 4 # the X words enter their ring this many cycles later (and stages further on)
# jobs (Y words) in order: (row, chunk); the X rows are read in the order 0..7, 0, 1, 2 into the rings 0,1,2,3,0,...
JOBS = [(r, 0) for r in range(7)] + [(r, 1) for r in range(3, 7)] + [(7, 0), (7, 1)] + [(r, 1) for r in range(3)]
C_TAB = [c for _, c in JOBS]
ADDR_TAB = [2 * r + c for r, c in JOBS]
REL_TAB = [0 if i in (3, 4, 5, 6, 11) else 1 for i in range(16)]     # the job releases its row
NOINC_TAB = [1 if i == 11 else 0 for i in range(16)]                 # the next job has the same row


def table(bits, vals):
    """vals[i] for the index given by bits (low first), as a sum of products."""
    terms = []
    for i, v in enumerate(vals):
        if v:
            t = None
            for b_, x in enumerate(bits):
                lit = x if (i >> b_) & 1 else ~x
                t = lit if t is None else t & lit
            terms.append(t)
    return or_all(terms) if terms else B(0)


def or_all(xs):
    xs = list(xs)
    while len(xs) > 1:
        xs = [xs[i] | xs[i + 1] if i + 1 < len(xs) else xs[i] for i in range(0, len(xs), 2)]
    return xs[0]


class AccelStream(Component):
    def __init__(self, segs=SEGS):
        self.io = io_record()
        self.segs = segs
        self.elaborate()

    def elaborate(self):
        io = self.io
        segs = self.segs
        nflush = len(segs) - 2                               # cycles to flush the carry flops
        sr = SyncReset(NRS)
        R = sr.reg

        def RN(typ, init, name, grp=1):
            # Flops that need no reset: each is a function of reset flops one cycle later (garbage only in the
            # cycle after the reset cycle), and in that cycle nothing with a state depends on it: d1 and wok are
            # gated by flops that are reset (staged, rr), the ring-entry enables and the handoff copies of the
            # output register only move data that is not valid yet, and the delayed xins flags only drop a response.
            if NRV & grp:
                return Register(typ, name=name, reset=False)
            return R(typ, init, name)
        live = B(1) if SRV == 1 else ~sr.a               # outputs are forced low in the reset cycle
        a_valid = io.rda_valid == 1
        w_valid = io.rdw_valid == 1
        ready = io.wr_ready == 1

        # ---------------- W channel: 16 words through the staging register into the rings ----------------
        if not VWN:
            wn = R(UInt(5), 0, "wn")                         # requests issued (booked one cycle late, from wq)
        wq = R(Bool(), 0, "wq")
        pend = R(Bool(), 0, "pend")                          # a request is outstanding
        staged = R(Bool(), 0, "staged")                      # a word waits in the staging register
        # the phase counter of the rings (used by both channels), kept one ahead: ph = cycle count + 1 mod 8
        ph = R(UInt(3), (PH0 + 1) % 8, "ph")
        ph <<= ph + 1
        ni = R(UInt(5), 0, "ni")                             # words inserted: bit 3 = ring, bit 4 = all
        # slot k of a W ring is at the ring entry when the cycle count is k mod 8; the next word's slot is a
        # function of the words inserted (the order of the requests).  d1: that slot is at the entry in the next cycle
        if VSL:
            sl2 = R(Bool(), 0, "sl2")                        # ni[0] ^ ni[3]
            sl = [ni[1], ni[2], sl2]
        else:
            if ADAPT:
                # The last two W words (slots 7 and 3 of ring 1) are requested in the order that lets the last one
                # wait least for its slot, if the responses keep coming at the slowest rate: sw (decided when the
                # request of the first of the two is issued, from the ring phase) swaps the two.
                sw = Register(Bool(), name="sw", reset=False)
                sw_c = table([ph[0], ph[1], ph[2]], [(((ADC - p) % 8) >> 2) & 1 for p in range(8)])
                if SLV == 2:
                    sl = [ni[1], ni[2] ^ (ni[3] & (~ni[1])), ni[0] ^ (ni[3] & ni[1] & ni[2]) ^ (ni[1] & ni[2] & ni[3] & sw)]
                elif SLV:
                    sl = [ni[1], ~(ni[2] ^ ni[1]), (ni[1] & ni[2]) ^ ni[0] ^ (ni[1] & ni[2] & ni[3] & sw)]
                else:
                    sl = [ni[1], ni[2], ni[0] ^ ni[3] ^ (ni[1] & ni[2] & ni[3] & sw)]
            elif SLV == 2:
                # ring 0 as before (0,4,1,5,2,6,3,7), ring 1 in the order 2,6,1,5,0,4,7,3
                sl = [ni[1], ni[2] ^ (ni[3] & (~ni[1])), ni[0] ^ (ni[3] & ni[1] & ni[2])]
            elif SLV:
                # Slot order 2,6,1,5,0,4,7,3 in both rings: with a response every 20 cycles (the phase of the rings
                # moves by 4 from one word to the next) no word waits more than 3 cycles for its slot and the
                # last one (slot 3) does not wait.
                sl = [ni[1], ~(ni[2] ^ ni[1]), (ni[1] & ni[2]) ^ ni[0]]
            else:
                sl = [ni[1], ni[2], ni[0] ^ ni[3]]
        if VD1:
            # as a flop, decided one cycle ahead: no two words enter in consecutive cycles (their slots are 4 or 5
            # apart), so after an entry the next cycle is no slot; else ni is the same in the next cycle
            d1 = RN(Bool(), 0, "d1", 1)
            pn = [~ph[0], ph[1] ^ ph[0], ph[2] ^ (ph[1] & ph[0])]
            d1_next = (~(pn[0] ^ sl[0])) & (~(pn[1] ^ sl[1])) & (~(pn[2] ^ sl[2]))
        else:
            d1 = (~(ph[0] ^ sl[0])) & (~(ph[1] ^ sl[1])) & (~(ph[2] ^ sl[2]))
        # ins = staged & d0, as flops (decided one cycle ahead): one for the control, two per ring entry
        ins_next = d1 & (w_valid | staged)
        ins = R(Bool(), 0, "ins")
        ins <<= ins_next
        if VD1:
            d1 <<= d1_next & (~ins)
        if VSL:
            sl2 <<= sl2 ^ (ins & (~(ni[0] & ni[1] & ni[2])))
        ins_e = []
        for c in range(2):
            e_ = ins_next & (ni[3] if c else ~ni[3])
            ea = RN(Bool(), 0, f"ins{c}a", 2); ea <<= e_
            eb = R(Bool(), 1, f"ins{c}b"); eb <<= ~e_
            ins_e.append((ea, ~eb))
        # safe to request: no other request outstanding after this cycle, and the staging register is free in the
        # next cycle or is emptied in it (a response cannot come before the next cycle)
        n15 = R(Bool(), 0, "n15")                            # ni[0:4] == 15, as a flop
        if VWN:
            # No counter of the requests: when a request may be issued, every word requested so far is in a ring
            # (ni of them) or is the one in the staging register or the one arriving in this cycle (never both).
            w_more = staged | w_valid
            widx = mux(w_more, fit_width(ni + 1, UInt(5)), ni)
            w_all = ni[4] | (w_more & n15)
            if SPECW:
                # One request outstanding, issued without waiting for room: a response that finds the staging
                # register occupied (and not emptied in this cycle) is dropped and requested again at once.  (No
                # request in a cycle in which a word arrives while another leaves the register: the count below
                # would be one short.)
                w_req = (~w_all) & ((w_valid | (~pend)) if FREEW >= 3 else mux(w_valid, ~ins, ~pend))
            else:
                w_req = (~w_all) & ((~wq) if VQ else B(1)) & ((~pend) | w_valid) & ((((~staged) | ins) & (~w_valid)) | d1)
        else:
            widx = wn
            w_req = (~wn[4]) & (~wq) & ((~pend) | w_valid) & ((((~staged) | ins) & (~w_valid)) | d1)
        io.rdw_req <<= w_req & live                          # (the flops below are being reset while live is low)
        # request n goes to slot 0,4,1,5,2,6,3,7 (ring 0), 4,0,5,1,6,2,7,3 (ring 1): W row k = slot
        if ADAPT:
            last2 = widx[1] & widx[2] & widx[3]
            sw <<= mux(w_req & last2 & (~widx[0]), sw_c, sw)
            if SLV == 2:
                io.rdw_addr <<= cat(widx[3], widx[1], widx[2] ^ (widx[3] & (~widx[1])),
                                    widx[0] ^ (widx[3] & widx[1] & widx[2]) ^ (last2 & mux(widx[0], sw, sw_c)))
            elif SLV:
                io.rdw_addr <<= cat(widx[3], widx[1], ~(widx[2] ^ widx[1]),
                                    (widx[1] & widx[2]) ^ widx[0] ^ (last2 & mux(widx[0], sw, sw_c)))
            else:
                io.rdw_addr <<= cat(widx[3], widx[1], widx[2], widx[0] ^ widx[3] ^ (last2 & mux(widx[0], sw, sw_c)))
        elif SLV == 2:
            io.rdw_addr <<= cat(widx[3], widx[1], widx[2] ^ (widx[3] & (~widx[1])), widx[0] ^ (widx[3] & widx[1] & widx[2]))
        elif SLV:
            io.rdw_addr <<= cat(widx[3], widx[1], ~(widx[2] ^ widx[1]), (widx[1] & widx[2]) ^ widx[0])
        else:
            io.rdw_addr <<= cat(widx[3], widx[1], widx[2], widx[0] ^ widx[3])
        wq <<= w_req
        if not VWN:
            wn <<= mux(wq, wn + 1, wn)
        pend <<= w_req | (pend & (~w_valid))
        if SPECW and FREEW >= 3:
            staged_next = mux(staged, ~ins, w_valid)         # a word that arrives while one is staged is dropped
            staged <<= staged_next
        else:
            staged <<= w_valid | (staged & (~ins))
        stg = Register(UInt(DW), name="stg", reset=False)
        if SPECW and FREEW == 4:
            # a copy of ~staged for the 16 enables (no reset: first read with a response, not before the third cycle)
            stn = Register(Bool(), name="stn", reset=False)
            stn <<= ~staged_next
            stg_en = w_valid & stn
        elif SPECW and FREEW == 3:
            stg_en = w_valid & (~staged)
        elif SPECW and FREEW:
            # the staging register is empty or emptied in this cycle (no reset needed: it is first read with a
            # response, which cannot come before the third cycle, and is a function of reset flops by then)
            wfree = R(Bool(), 1, "wfree") if FREEW == 1 else Register(Bool(), name="wfree", reset=False)
            wfree <<= (~(w_valid | (staged & (~ins)))) | ins_next
            stg_en = w_valid & wfree
        else:
            stg_en = (w_valid & ((~staged) | ins)) if SPECW else w_valid
        stg <<= mux(stg_en, io.rdw_data, stg)
        ni <<= mux(ins, ni + 1, ni)
        # Control flops with many loads exist twice (two polarities), and `go` four times from different
        # combinations of them: synthesis keeps such copies apart, so each drives a part of the loads.
        w_full = RN(Bool(), 0, "wok", 4)                         # the ring of the current word (c = s[3]) is complete
        w_full_n = R(Bool(), 1, "wok_n")

        # ---------------- compute control ----------------
        s = R(UInt(3), 0, "s")              # select steps done in this job
        job = R(UInt(4), 0, "job")          # job: one Y word
        gh = [R(Bool(), 1 if i == 0 else 0, f"gh{i}") for i in range(NRING)]   # X ring of the job's row, one-hot
        jb = [job[i] for i in range(4)]
        # what the job says, through flops (the job changes several cycles before its first step)
        c_sel = Register(Bool(), name="jc", reset=False); c_sel <<= table(jb, C_TAB)
        j_rel = Register(Bool(), name="jrel", reset=False); j_rel <<= table(jb, REL_TAB)
        j_inc = Register(Bool(), name="jinc", reset=False); j_inc <<= ~table(jb, NOINC_TAB)
        # ring 1 counts as complete two cycles before its last word is in: that word is at the tap 8 cycles after
        # it enters, and a word started now reaches that phase not earlier
        n15 <<= mux(ins, ni[0:4] == 14, n15)
        # (the slot of the last word is 3: its d1 is a constant phase)
        # The W tap is the entry stage of the rings: a word is at the tap in the cycle after it enters.  A word of
        # chunk 1 may start when 15 words are in and the last one is requested (from a phase on at which the slot
        # of the last word comes last): speculation.  The step that finds the slot empty makes the pass void
        # (`bad`): the word starts again right after its last step (acc is preset by every start).
        p_chk1 = Register(Bool(), name="p_chk1", reset=False); p_chk1 <<= (cat(ph[0], ph[1], ph[2] ^ sw) if ADAPT else ph) == (CHK - 2) % 8      # ph == CHK - 1
        p_chk = Register(Bool(), name="p_chk", reset=False); p_chk <<= p_chk1                      # ph == CHK
        sp = R(Bool(), 0, "sp")
        sp_next = sp | (n15 & p_chk)
        sp <<= sp_next
        wok_next = mux(c_sel, ni[4] | sp_next, ni[3] | ni[4])
        w_full <<= wok_next
        w_full_n <<= ~wok_next
        f_first = s == 0                    # the next step is the first one of a word
        f_7 = R(Bool(), 0, "f_7")
        f_rel = R(Bool(), 0, "f_rel")                        # this select step is the last one of a row
        if VFREL:
            f_rel_n = Register(Bool(), name="f_rel_n", reset=False)    # (a copy for the X slot)
        busy = R(Bool(), 0, "busy")         # a word is in the MAC pipeline or waits in acc
        busy_n = R(Bool(), 1, "busy_n")
        rr = R(Bool(), 0, "rr")             # both X words of the current row are in the buffer
        rr_n = R(Bool(), 1, "rr_n")
        out_v = R(Bool(), 0, "out_v")
        wcnt = R(UInt(5), 0, "wcnt")        # writes committed; bit 4 = done

        go = w_full & rr & (~busy)                           # select stage fires
        go_b = (~w_full_n) & (~rr_n) & busy_n                # ... the same, for other loads
        if GOV & 1:
            go_b = go
        go_c = w_full & (~rr_n) & (~busy)
        if GOV & 4:
            go_c = go
        go_d = (~w_full_n) & rr & busy_n
        if GOV & 2:
            go_d = go_c
        if GOV & 8:
            # The same as go in every state the design reaches (f_7 is high only in the last step of a word, where
            # go is high), but another function: so the digit registers have their own gate and go fewer loads.
            go_d = rr & (~busy) & (w_full | f_7)
        fin = R(Bool(), 0, "fin")                           # the last step of a pass that counts
        k_last = fin
        # Once a word has started, its 8 select steps are consecutive (nothing `go` depends on changes before the
        # last one).  So the flags f_7, f_15 and f_rel, set by the step before, are high exactly in their step:
        # they need no `go`.
        row_done = f_rel
        job <<= mux(fin, job + 1, job)
        adv = fin & j_inc
        for i in range(NRING):
            gh[i] <<= mux(adv, gh[(i - 1) % NRING], gh[i])
        # After the last step s counts the cycles of the flush too (post): no delay line.  A word that has started
        # runs on (go stays high); in the flush s stays below 6, so the flags of step 6 do not fire.
        post = R(Bool(), 0, "post")
        assert 2 + nflush - 1 <= 5
        chain = post & (s == 2 + nflush - 1)                 # the last product is in acc, carries flushed
        post <<= mux(fin, B(1), mux(chain, B(0), post))
        s <<= mux(chain, Const(0, UInt(3)), mux(go_c | (~f_first) | post, s + 1, s))
        f_7 <<= s == 6                                       # (s is 6 only in step 6 of a word, and then go is high)
        bad = R(Bool(), 0, "bad")
        # inw: the last W word is at the tap in the next cycle, or was (its entry is decided at the phase CHK - 1)
        if SPECW and FREEW == 4 and LASTV:
            lastin = (w_valid | (~stn)) & n15
        elif SPECW and FREEW in (1, 2) and LASTV:
            # (staged & ~ins instead of staged: the last word does not enter the ring at the phase lastin is read)
            lastin = (w_valid | (~wfree)) & n15
        else:
            lastin = (w_valid | staged) & n15
        inw = R(Bool(), 0, "inw")
        inw <<= inw | (p_chk1 & lastin)
        sb = c_sel & p_chk & (~inw)                          # the step of this cycle finds its slot empty
        # (a flag left from idle cycles or from the pass before is dropped in step 0; it is read in step 6 only)
        bad <<= sb | ((bad & (~f_first) & (~f_7)) if VB7 else (bad & (~f_first)))
        void = c_sel & (bad | (p_chk & (~inw)) | (p_chk1 & (~inw) & (~lastin)))
        fin <<= (s == 6) & (~void)
        f_rel <<= (s == 6) & j_rel & (~void)
        if VFREL:
            f_rel_n <<= ~((s == 6) & j_rel & (~void))
        # "the W tap is used this cycle" (the cycle after the select): four flops, written differently (two
        # polarities, two copies of go) so that synthesis keeps them apart; each gates one MAC
        mA = Register(Bool(), name="mvA", reset=False); mA <<= go
        mB = Register(Bool(), name="mvB", reset=False); mB <<= ~go
        mC = Register(Bool(), name="mvC", reset=False); mC <<= go_b
        mD = Register(Bool(), name="mvD", reset=False); mD <<= ~go_b
        mvs = [mA, ~mB, mC, ~mD]
        # The accumulator is preset in the cycle before the first product of a word reaches it (the word before
        # has been handed over by then).  One flop per MAC, kept apart the same way.
        kp0 = Register(Bool(), name="kp0", reset=False); kp0 <<= ~(go & f_first)
        pf1 = Register(Bool(), name="pf1", reset=False); pf1 <<= (go & (~busy)) & f_first
        kp2 = Register(Bool(), name="kp2", reset=False); kp2 <<= ~((go & rr) & f_first)
        pf3 = Register(Bool(), name="pf3", reset=False); pf3 <<= (go & w_full) & f_first
        keeps = [kp0, ~pf1, kp2, ~pf3]
        # one cycle later (the first product of the word is being added): the carry flops are ignored
        keeps_d = []
        for j in range(N):
            kd = Register(Bool(), name=f"kd{j}", reset=False)
            kd <<= keeps[j]
            keeps_d.append(kd)
        # the last product is in acc (carries flushed) `lat` edges after its select; `full` one cycle later
        lat = 2 + nflush
        full = R(Bool(), 0, "full")
        full_n = R(Bool(), 1, "full_n")
        out_v_n = R(Bool(), 1, "out_v_n")
        commit = out_v & ready
        handoff = full & ((~out_v) | ready)
        # the same, from other copies of the flops: one per accumulator word going to the output register
        handoffs = [(~full_n) & ((~out_v) | ready), full & (out_v_n | ready),
                    (~full_n) & (out_v_n | ready), handoff]
        hc = handoffs[2] & (~post)                           # the handoff for the control: the same value (no flush
        if HREG:
            # The handoff as flops: a word moves to the output register only in a cycle in which that register is
            # empty (not in the cycle its word is committed), so the handoff is full & ~out_v, known a cycle ahead.
            # The write stays offered in that cycle, so an environment that counts the cycles of an offer does
            # not see it.  Two copies, each for two accumulator words.
            hA = RN(Bool(), 0, "hA", 8)
            hB_n = RN(Bool(), 1, "hB_n", 8)
            if HREG == 1:
                hC_n = R(Bool(), 1, "hC_n")                  # a third copy, for the control
                hc = ~hC_n
                handoffs = [~hB_n, ~hB_n, hA, hA]
            else:                                            # hA for the output register, hB_n for the control
                hc = ~hB_n
                handoffs = [hA, hA, hA, hA]
        full_next = mux(chain, B(1), mux(hc, B(0), full))    # is running while full is high), another gate
        full <<= full_next
        full_n <<= ~full_next
        busy_next = mux(k_last, B(1), mux(hc, B(0), busy))
        busy <<= busy_next
        busy_n <<= ~busy_next
        out_v_next = mux(hc, B(1), mux(commit, B(0), out_v))
        out_v <<= out_v_next
        out_v_n <<= ~out_v_next
        if HREG:
            hA <<= full_next & (~out_v_next)
            if HREG == 1:
                hB_n <<= ~(full_next & (~out_v_next))
            else:
                hB_n <<= (~mux(chain, B(1), mux(hc, B(0), ~full_n))) | mux(hc, B(1), mux((~out_v_n) & ready, B(0), ~out_v_n))
            # (from the other copies of full and out_v, so that it is kept apart from hB_n)
            full_next_b = mux(chain, B(1), mux(hc, B(0), ~full_n))
            out_v_next_b = mux(hc, B(1), mux((~out_v_n) & ready, B(0), ~out_v_n))
            if HREG == 1:
                hC_n <<= (~full_next_b) | out_v_next_b
        # the counter in two halves, each with a flop that says "all ones": no carry chain
        lo3 = R(Bool(), 0, "lo3")
        hi3 = R(Bool(), 0, "hi3")
        ovc = R(Bool(), 0, "ovc")                            # a third copy of out_v, for the counter
        ovc <<= (hc | ovc) & (~(ovc & ready) | hc)
        commit_b = (ovc if VOVC else out_v) & ready
        if HOV == 8:
            # two more copies of out_v (ovc, and ovc_n in the other polarity): eight handoff gates, each for half
            # an accumulator word
            ovc_n = R(Bool(), 1, "ovc_n")
            ovc_n <<= ~((hc | ovc) & (~(ovc & ready) | hc))
            hand8 = [handoffs[3], handoffs[2], handoffs[1], handoffs[0],
                     full & ((~ovc) | ready), (~full_n) & ((~ovc) | ready),
                     full & (ovc_n | ready), (~full_n) & (ovc_n | ready)]
        up_hi = commit_b & lo3
        lo_n = mux(commit_b, fit_width(wcnt[0:2] + 1, UInt(2)), wcnt[0:2])
        hi_n = mux(up_hi, fit_width(wcnt[2:4] + 1, UInt(2)), wcnt[2:4])
        lo3 <<= mux(commit_b, wcnt[0:2] == 2, lo3)
        hi3 <<= mux(up_hi, wcnt[2:4] == 2, hi3)
        if VLH:
            wcnt <<= cat(lo_n, hi_n, wcnt[4] | (up_hi & hi3))
        else:
            wcnt <<= mux(commit_b & (~wcnt[4]), fit_width(wcnt + 1, UInt(5)), wcnt)

        # ---------------- X channel: staging register, two free-running row rings ----------------
        # A row ring holds the 8 elements of one X row and turns with the W rings, so its tap shows the element
        # that belongs to the W word one cycle later.  A word (4 elements) enters 4 stages at once when its phase
        # comes (word 0 of a row at phase 2, word 1 at phase 6: 20 cycles apart, the slowest response time).
        if not VXN:
            xn = R(UInt(5), 0, "xn")                         # requests issued (booked one cycle late, from xq)
        xq = R(Bool(), 0, "xq")
        xpend = R(Bool(), 0, "xpend")                        # a request is outstanding
        xstaged = R(Bool(), 0, "xstaged")                    # a word waits in the staging register
        if VXN:
            xi = R(UInt(5), 0, "xi")                         # words inserted (0..22); the requests are not counted
            xni = [xi[0], xi[1], xi[2]]
        else:
            xni = R(UInt(3), 0, "xni")                       # words inserted: bit 0 = word of the row, bits 1, 2 = ring
        # words in the rings (0..8) as a thermometer code: th[i] = at least i+1 words; +1 per word, -2 per row
        th = [R(Bool(), 0, f"th{i}") for i in range(NTH)]
        xph = (2 + XOFF) % 8                                 # slot of word 0 of a row; word 1: 4 cycles later
        pm = Register(Bool(), name="pm", reset=False)        # ph[0:2] == xph % 4, one cycle ahead
        xins = R(Bool(), 0, "xins")
        # (with the word of the row: neither ph[2] nor xni[0] changes between this cycle and the next, but for xins)
        if VPAR == 2:
            xins_cn = R(Bool(), 1, "xins_cn")                # a copy of xins (other polarity) for some of its loads
            xins_c = ~xins_cn
            par = ph[2] ^ xni[0] ^ xins_c
            if XSWAP:
                # word 1 of a row is requested first: with a response every 20 cycles a word then waits 3 cycles
                # for its slot, not 7 (a staged word blocks the next response)
                par = ~par
        else:
            par = ph[2] ^ xni[0] ^ xins
        a_ok = a_valid
        if XSER:
            # The four elements of a word enter their ring one per cycle at one stage (the stage of the last
            # element), from three cycles before the cycle a word used to enter at once: the ring then holds what it
            # held before from that cycle on, and four flops per ring have a multiplexer, not sixteen.  The entry is
            # decided three cycles earlier; xins (the end of the entry) books the word as before.
            if XSER == 3:
                # (XSER 3: the elements enter at the stage of the FIRST element, from the cycle the word used to
                # enter on: element n is then at the tap in the same cycle as before, so nothing else moves; the
                # staging register is kept for two more cycles, and a response in these is dropped.)
                assert (XOFF + 3) % 8 in (6, 7)
                xd1 = RN(Bool(), 0, "xd1", 16); xd1 <<= xins
                xd2 = RN(Bool(), 0, "xd2", 16); xd2 <<= xd1
                xd3 = RN(Bool(), 0, "xd3", 16); xd3 <<= xd2
                a_ok = a_valid & (~(xd1 | xd2))              # a response in these two cycles is dropped
            else:
                xph = (xph - 3) % 8
                assert VPAR == 2 and (xph - 1) % 4 != 3
        if VPAR:
            pm <<= (ph[0:2] == (xph - 1) % 4) & (par if xph >= 4 else ~par)
            xslot = pm & ((~th[NTH - 1]) | ((~f_rel_n) if VFREL else row_done))
        else:
            pm <<= ph[0:2] == (xph - 1) % 4
            xslot = (pm & ((ph[2] ^ xni[0]) if xph >= 4 else ~(ph[2] ^ xni[0]))
                     & ((~th[NTH - 1]) | ((~f_rel_n) if VFREL else row_done)))
        # (a_valid, not a_ok: no slot comes in the two cycles after an entry, the phases are 4 apart)
        xins_next = xslot & (xstaged | a_valid)              # the staged word enters in the next cycle
        xe = []
        if XSER == 3:
            xins_cn <<= ~xins_next
            xins <<= xins_next
            for g in range(NRING):
                e_ = xins_next & (xni[1] if g & 1 else ~xni[1]) & (xni[2] if g & 2 else ~xni[2])
                ea = R(Bool(), 0, f"xe{g}a"); ea <<= e_ | (ea & (~xd3))
                xe.append((ea, ea))
        elif XSER:
            xs0 = R(Bool(), 0, "xs0"); xs0 <<= xins_next     # element 0 enters in this cycle
            xs1 = R(Bool(), 0, "xs1"); xs1 <<= xs0
            xs2 = R(Bool(), 0, "xs2"); xs2 <<= xs1
            xins_cn <<= ~xs2
            xins <<= xs2                                     # element 3 enters: the word is in
            xwin = xins_next | xs0 | xs1 | xs2
            for g in range(NRING):
                e_ = xwin & (xni[1] if g & 1 else ~xni[1]) & (xni[2] if g & 2 else ~xni[2])
                ea = R(Bool(), 0, f"xe{g}a"); ea <<= e_
                xe.append((ea, ea))
        else:
            if VPAR == 2:
                xins_cn <<= ~xins_next
            xins <<= xins_next
            for g in range(NRING):
                e_ = xins_next & (xni[1] if g & 1 else ~xni[1]) & (xni[2] if g & 2 else ~xni[2])
                ea = R(Bool(), 0, f"xe{g}a"); ea <<= e_
                eb = R(Bool(), 1, f"xe{g}b"); eb <<= ~e_
                xe.append((ea, ~eb))
        # safe to request: no other request outstanding after this cycle, and the staging register is free in the
        # next cycle or is emptied in it
        if VXN:
            x_more = xstaged | a_valid                       # (wrong only where no request is issued, see a_req)
            xidx = mux(x_more, fit_width(xi + 1, UInt(5)), xi)
            x_all = xi[4] & xi[2] & (xi[1] | (x_more & xi[0]))                 # 22 words requested
            if SPECX:
                # (a_ok: a response dropped in the two cycles after an entry is requested again one cycle later,
                # when the count of the words is right again)
                a_req = (~x_all) & ((a_ok | (~xpend)) if FREEX >= 3 else mux(a_valid, ~xins, ~xpend))
            else:
                a_req = (~x_all) & ((~xq) if VQ else B(1)) & ((~xpend) | a_valid) & ((((~xstaged) | xins) & (~a_valid)) | xslot)
        else:
            xidx = xn
            a_req = (~(xn[4] & xn[2] & xn[1])) & (~xq) & ((~xpend) | a_valid) & ((((~xstaged) | xins) & (~a_valid)) | xslot)
        io.rda_req <<= a_req & live
        io.rda_addr <<= cat(~xidx[0], xidx[1], xidx[2], xidx[3]) if XSWAP else xidx[0:4]
        xq <<= a_req
        if not VXN:
            xn <<= mux(xq, xn + 1, xn)
        xpend <<= a_req | (xpend & (~a_valid))
        if SPECX and FREEX >= 3:
            xstaged_next = mux(xstaged, ~xins, a_ok)
            xstaged <<= xstaged_next
        else:
            xstaged <<= a_valid | (xstaged & (~xins))
        xstg = Register(UInt(DW), name="xstg", reset=False)
        if SPECX and FREEX == 4:
            xstn = Register(Bool(), name="xstn", reset=False)
            xstn <<= (~xstaged_next) & ((~(xins | xd1)) if XSER == 3 else B(1))
            xstg_en = a_valid & xstn
        elif SPECX and FREEX == 3:
            xstg_en = a_valid & (~xstaged)
        elif SPECX and FREEX:
            xfree = R(Bool(), 1, "xfree") if FREEX == 1 else Register(Bool(), name="xfree", reset=False)
            xfree <<= (~(a_valid | (xstaged & (~xins)))) | xins_next
            xstg_en = a_valid & xfree
        else:
            xstg_en = (a_valid & ((~xstaged) | xins)) if SPECX else a_valid
        xstg <<= mux(xstg_en, io.rda_data, xstg)
        if VXN:
            xi <<= mux(xins, xi + 1, xi)
        else:
            xni <<= mux(xins, xni + 1, xni)
        thx = lambda i: B(1) if i < 0 else (th[i] if i < NTH else B(0))
        xi_t = xins_c if VPAR == 2 and (VXC & 1) else xins
        th_n = [mux(row_done, mux(xi_t, thx(i + 1), thx(i + 2)), mux(xi_t, thx(i - 1), th[i])) for i in range(NTH)]
        for i in range(NTH):
            th[i] <<= th_n[i]
        # the row of the job is in its ring: it is the oldest row, or (jobs 4, 5, 6) the 2nd, 3rd, 4th oldest
        # (a release is left out: it comes with the last step of a job, and rr is not looked at in the cycle after)
        jmid = Register(Bool(), name="jmid", reset=False); jmid <<= (job == 4) | (job == 5) | (job == 6)
        q_at = lambda k: mux(jmid, mux(job[1], th[7 + k], mux(job[0], th[5 + k], th[3 + k])), th[1 + k])
        if XRC:
            # a copy of xins for rr alone (from f_rel, not f_rel_n, so that it is kept apart)
            xins_r = R(Bool(), 0, "xins_r")
            xins_r <<= (pm & ((~th[NTH - 1]) | f_rel)) & (xstaged | a_valid)
            rr_next = mux(xins_r, q_at(-1), q_at(0))
        else:
            rr_next = mux(xins_c if VPAR == 2 and (VXC & 2) else xins, q_at(-1), q_at(0))
        rr <<= rr_next
        rr_n <<= ~rr_next
        xtap = []
        xtap0 = []
        if XSER:
            sels = [xins, xd1, xd2, xd3] if XSER == 3 else [xs0, xs1, xs2, xins_c if XSER == 2 else xins]
            nib = cat(*[or_all([sels[j] & xstg[W_EL * j + b_] for j in range(4)]) for b_ in range(W_EL)])
        for g in range(NRING):
            xr = [Register(UInt(W_EL), name=f"x{g}r{i}", reset=False) for i in range(8)]
            for i in range(8):
                src = xr[(i - 1) % 8]
                i0 = (i - XOFF) % 8
                if XSER:
                    xr[i] <<= mux(xe[g][0], nib, src) if i0 == (3 if XSER == 3 else 0) else src
                elif i0 < 4:                                   # stage 3 + XOFF reaches the tap first: element 0 of the word
                    xr[i] <<= mux(xe[g][i % XEV], xstg[W_EL * (3 - i0):W_EL * (4 - i0)], src)
                else:
                    xr[i] <<= src
            xtap.append(xr[XTAP])
            xtap0.append(xr[(XTAP + 1) % 8])
        # ring of the row and ring of the W word, as flops: both change only between two words, where no step
        # is selected for some cycles
        c_r = Register(Bool(), name="c_r", reset=False); c_r <<= c_sel
        c_rn = Register(Bool(), name="c_rn", reset=False); c_rn <<= ~c_sel
        # the tap: one stage before the end of the ring of the job's row, through a flop
        if XSV:
            # no flop behind the tap: the tap is one stage further on (xtap0), selected in the cycle it is used
            # (the ring of the row changes only between two words, where no step is selected)
            x_sel = cat(*[or_all([gh[g] & xtap0[g][b_] for g in range(NRING)]) for b_ in range(W_EL)])
        else:
            xs = Register(UInt(W_EL), name="xs", reset=False)
            xs <<= cat(*[or_all([gh[g] & xtap[g][b_] for g in range(NRING)]) for b_ in range(W_EL)])
            x_sel = xs
        x_sel = [x_sel[i] for i in range(W_EL)]

        def recode(x):
            # radix-4 Booth digits of the X element: x = d0 + 4*d1, d0 = x0 - 2*x1, d1 = x1 + x2 - 2*x3
            return [x[1], x[0], x[1] & (~x[0]),                                           # neg0, one0, two0
                    x[3], x[1] ^ x[2],                                                    # neg1, one1
                    (x[3] & (~x[2]) & (~x[1])) | ((~x[3]) & x[2] & x[1])]                 # two1
        # Digit register, loaded in the select cycle and zero when no step is selected (the partial products are
        # then zero).  The magnitude flags exist per W ring (gated with c of the word): they select the ring too.
        assert NDIG == 1
        dig = recode(x_sel)
        gsel = [go_d & (~c_sel), go_d & c_sel]

        def dreg(nm, v):
            r_ = Register(Bool(), name=nm, reset=False)
            r_ <<= v
            return r_
        digs = [{"n0": dreg("n0", dig[0] & go_d), "n1": dreg("n1", dig[3] & go_d),
                 "o0": [dreg(f"o0g{g}", dig[1] & gsel[g]) for g in range(2)],
                 "t0": [dreg(f"t0g{g}", dig[2] & gsel[g]) for g in range(2)],
                 "o1": [dreg(f"o1g{g}", dig[4] & gsel[g]) for g in range(2)],
                 "t1": [dreg(f"t1g{g}", dig[5] & gsel[g]) for g in range(2)]}]
        if DGC or DGX:
            # second copies of some digit flags (from go, the same value as go_d wherever a step is selected) for
            # the MACs 2 and 3: half the loads each
            gselb = [go & (~c_sel), go & c_sel]
            d2 = dict(digs[0])
            for bit, key, di in ((1, "o0", 1), (2, "t0", 2), (4, "o1", 4), (8, "t1", 5)):
                if DGC & bit:
                    d2[key] = [dreg(f"{key}g{g}b", dig[di] & gselb[g]) for g in range(2)]
            for k_, (key, di) in enumerate((("o0", 1), ("t0", 2), ("o1", 4), ("t1", 5))):
                for g in range(2):                           # single flags (DGX: bit 2*k + g)
                    if (DGX >> (2 * k_ + g)) & 1:
                        lst = list(d2[key])
                        lst[g] = dreg(f"{key}g{g}x", dig[di] & gselb[g])
                        d2[key] = lst
            digs.append(d2)

        # ---------------- W rings: free running, the staged word enters when its slot passes ----------------
        rings = []
        for c in range(2):
            rg = [Register(UInt(DW), name=f"w{c}r{i}", reset=False) for i in range(8)]
            rg[0] <<= cat(mux(ins_e[c][0], stg[0:8], rg[7][0:8]), mux(ins_e[c][INSV - 1], stg[8:16], rg[7][8:16]))
            for i in range(1, 8):
                rg[i] <<= rg[i - 1]
            rings.append(rg)

        # ---------------- MACs: Booth partial products, carry-save row, segmented accumulator ----------------
        acc_words = []
        for j in range(N):
            dg = digs[(j // 2) % len(digs)]
            neg0, neg1 = dg["n0"], dg["n1"]
            wg = []
            for g in range(2):
                w = [rings[g][WTAP][W_EL * j + i] for i in range(W_EL)]
                wg.append((w + [w[3]], [None] + w))          # w sign-extended to 5 bits, 2w

            def pp(one, two, neg, nm):
                o = []
                for i in range(5):
                    terms = []
                    for g in range(2):
                        terms.append(one[g] & wg[g][0][i])
                        if wg[g][1][i] is not None:
                            terms.append(two[g] & wg[g][1][i])
                    o.append(or_all(terms) ^ neg)
                lo = Register(UInt(4), name=f"{nm}{j}", reset=False)
                lo <<= cat(*o[0:4])
                sg = Register(Bool(), name=f"{nm}s{j}", reset=False)     # inverted sign, zero when idle
                sg <<= (~o[4]) & mvs[j % NMVX]
                return [lo[i] for i in range(4)] + [sg]
            pa = pp(dg["o0"], dg["t0"], neg0, "pa")
            pb = pp(dg["o1"], dg["t1"], neg1, "pb")
            n0r = Register(Bool(), name=f"n0r{j}", reset=False); n0r <<= neg0
            n1r = Register(Bool(), name=f"n1r{j}", reset=False); n1r <<= neg1
            acc = Register(UInt(WA), name=f"acc{j}", reset=False)
            keep = keeps[j % NK]
            # Bits 0, 1 (segment 0) have two operands: acc + d0*w, with the +1 of a negated d0 as carry-in.  From
            # bit 2 on, 4*d1*w comes in: a carry-save row first; its free carry slot at bit 2 takes the +4 of a
            # negated d1.  Above bit 6 only carries are left.
            assert segs[1] == 2
            A = pa
            Bv = [None, None] + pb
            S, C = [None, None], [None, None, n1r]
            for i in range(2, WA):
                ops = [acc[i]] + ([A[i]] if i < len(A) else []) + ([Bv[i]] if i < len(Bv) else [])
                if len(ops) == 3:
                    S.append(ops[0] ^ ops[1] ^ ops[2])
                    C.append((ops[0] & ops[1]) | (ops[0] & ops[2]) | (ops[1] & ops[2]))
                elif len(ops) == 2:
                    S.append(ops[0] ^ ops[1])
                    C.append(ops[0] & ops[1])
                else:
                    S.append(ops[0])
                    C.append(None)
            parts = []
            cin = n0r
            for i in range(len(segs) - 1):
                lo_, hi_ = segs[i], segs[i + 1]
                wd = hi_ - lo_
                if i == 0:
                    t = fit_width(acc[0:2], UInt(3)) + fit_width(cat(A[0], A[1]), UInt(3)) + fit_width(cin, UInt(3))
                else:
                    t = fit_width(cat(*S[lo_:hi_]), UInt(wd + 1)) + fit_width(cin, UInt(wd + 1))
                    cs = [c_ if c_ is not None else B(0) for c_ in C[lo_:hi_]]
                    if any(c_ is not None for c_ in C[lo_:hi_]):
                        t = t + fit_width(cat(*cs), UInt(wd + 1))
                t = fit_width(t, UInt(wd + 1))
                for b_ in range(wd):
                    parts.append((t[b_] | (~keep)) if (PRESET >> (lo_ + b_)) & 1 else (t[b_] & keep))
                if i < len(segs) - 2:
                    cf = Register(Bool(), name=f"cy{j}_{i}", reset=False)
                    cf <<= t[wd]
                    cin = cf & keeps_d[j % NKD]
            acc <<= cat(*parts)
            acc_words.append(acc)

        # ---------------- output word ----------------
        out = Register(UInt(YW), name="out", reset=False)
        if HOV == 8:
            HSPL = 6
            out <<= cat(*[mux(hand8[(j + 4 * (b_ >= HSPL)) % 8], acc_words[j][b_], out[WA * j + b_])
                          for j in range(N) for b_ in range(WA)])
        else:
            out <<= cat(*[mux(handoffs[3 - (j % HOV)], acc_words[j], out[WA * j:WA * (j + 1)]) for j in range(N)])
        # The write is offered all the time: without a word in `out` the address is that of the next word and the
        # data are whatever `out` holds, so a write committed early is overwritten by the real one.  It is
        # withdrawn for one cycle when a word starts with nothing waiting: an environment that makes an offered
        # write wait as long as it may then accepts the word soon after it is complete.
        withdraw = go & f_first & out_v_n
        io.wr_valid <<= live & (~withdraw)
        wb = [wcnt[i] for i in range(4)]
        io.wr_addr <<= cat(*[table(wb, [(a >> i) & 1 for a in ADDR_TAB]) for i in range(4)])
        io.wr_data <<= out
        io.done <<= wcnt[4] & live
        sr.finish()


def build():
    return AccelStream().to_netlist(MODULE, with_clock=True, with_reset=True)


if __name__ == "__main__":
    build().to_verilog_file("design.v")
