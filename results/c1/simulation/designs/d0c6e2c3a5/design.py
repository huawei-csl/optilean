"""accel_core, variant `cached_w3`: all of W is cached, X is streamed twice.

W responses are written into word 7 of an 8-word input chain B (the earlier words of the chunk shift down one cycle
later, so the shift strobes are registers). Eight shifts then move a full chunk from B into ring A, the ring the
datapath reads and rotates. Chunk 0 is moved as soon as it is complete, chunk 1 is requested right after that, fills
B while pass 0 runs and is moved into A during the last write of pass 0, so pass 1 follows without waiting for the
W channel.

Datapath as in `stream2p_nr20`: X words through a 2-word buffer, every X element in two cycles (radix-4 Booth digits),
registered Booth controls and partial products, accumulators in 3/3/5-bit chunks with saved carries between them
(two flush cycles before a word is offered for writing). Data registers carry no reset (depth-2 MemoryPrimitive
arrays at address 0); `clr` is held for the first cycles after reset so the accumulators start from zero.
High-fanout strobes are kept in several registers of different form, each driving a part of the loads.

Credits: an X request is issued only while outstanding + buffered words < 2 (or in the last two steps of a word,
when the buffer is about to free), a W request only while fewer than 2 are outstanding, and chunk 1 only once
chunk 0 has left B. wr_valid is a register and does not depend on wr_ready.
"""
from __future__ import annotations

from spire import Component, IORecord, Input, Output, UInt
from spire.expr import Const, Register, cat, mux
from spire.primitives import MemoryPrimitive

MODULE = "accel_core"
N, W, WA = 4, 4, 11


class DReg:
    """A data register without reset: a depth-2 MemoryPrimitive used at address 0. `q` is the stored value;
    `set(d, en)` wires the next value (written when `en`, default every cycle)."""

    def __init__(self, width, name):
        self.m = MemoryPrimitive(UInt(width), depth=2, name=name)
        self.m.io.write_addr <<= Const(0, UInt(1))
        self.m.io.read_addr <<= Const(0, UInt(1))
        self.q = self.m.io.read_data
        self.width = width

    def set(self, d, en=None):
        self.m.io.write_data <<= d
        self.m.io.write_enable <<= Const(1, UInt(1)) if en is None else en


def rep(b, n):
    return cat(*([b] * n))


def or_all(xs):
    r = xs[0]
    for x in xs[1:]:
        r = r | x
    return r


def booth_pp(w, sel, neg):
    """w: 4-bit two's-complement word element; sel[s]: add w << s (one-hot or none); neg: subtract instead.
    Returns the 11-bit addend (already inverted when neg; the +1 is the adder's carry-in)."""
    wb = [w[i] for i in range(4)]

    def wext(n):
        return None if n < 0 else wb[min(n, 3)]

    bits = []
    for i in range(7):
        terms = [sel[s] & wext(i - s) for s in range(4) if wext(i - s) is not None]
        bits.append(or_all(terms) ^ neg)
    sign = (or_all(list(sel)) & wb[3]) ^ neg
    return cat(*bits, *([sign] * (WA - 7)))


def booth_bits(w, sel, neg, anysel):
    """The 6 distinct low bits and the sign of (w << s) with optional inversion: bits 6.. all equal the sign."""
    wb = [w[i] for i in range(4)]

    def wext(n):
        return None if n < 0 else wb[min(n, 3)]

    bits = []
    for i in range(6):
        terms = [sel[s] & wext(i - s) for s in range(4) if wext(i - s) is not None]
        bits.append(or_all(terms) ^ neg)
    bits.append((anysel & wb[3]) ^ neg)
    return cat(*bits)


def add_cin(a, b, cin, width):
    """a + b + cin as ONE adder: ({a,1} + {b,cin}) >> 1."""
    s = cat(Const(1, UInt(1)), a) + cat(cin, b)
    return s[1:width + 1]


class AccelCachedW3(Component):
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
        av, wv, wrdy = io.rda_valid, io.rdw_valid, io.wr_ready
        R1 = lambda name: Register(UInt(1), init=0, name=name)

        # ---------------- state ----------------
        ring = [DReg(16, f"ring{k}") for k in range(8)]         # ring A: the chunk in use
        ringb = [DReg(16, f"ringb{k}") for k in range(8)]       # chain B: the chunk being received
        sb_t = [DReg(1, f"sb_t{g}") for g in range(4)]          # shift / hold strobes of B words 0..6
        sb_c = [DReg(1, f"sb_c{g}") for g in range(4)]
        xf_act = R1("xf_act")                                   # B is being shifted into A (eight cycles)
        xcnt_r = DReg(3, "xcnt")                                # zero whenever no transfer runs
        xcnt = xcnt_r.q
        xsel = DReg(1, "xsel")                                  # xf_act one cycle later: ring A takes B's head
        t0done = R1("t0done")                                   # chunk 0 is in A
        t1done = R1("t1done")                                   # chunk 1 is in A
        wreq = Register(UInt(5), init=0, name="wreq")      # W requests issued (0..16)
        wout = Register(UInt(2), init=0, name="wout")      # W requests outstanding
        c1ok = R1("c1ok")                                  # chunk 1 may be requested (the ring is free)
        xreq = Register(UInt(6), init=0, name="xreq")      # X requests issued (0..32)
        xout = Register(UInt(2), init=0, name="xout")      # X requests outstanding
        xc_r = DReg(16, "xc")
        xc = xc_r.q
        xc_v = R1("xc_v")
        xw_r = DReg(16, "xw")
        xw = xw_r.q
        xw_v = R1("xw_v")
        run = R1("run")
        step = Register(UInt(3), init=0, name="step")
        prev = R1("prev")
        # Booth controls, true form for columns 0..1 and complement form for columns 2..3
        selp = [DReg(1, f"sel{s}") for s in range(4)]
        seln = [DReg(1, f"nsel{s}") for s in range(4)]
        negp, negn = DReg(1, "neg"), DReg(1, "nneg")
        anyp, anyn = DReg(1, "anysel"), DReg(1, "nanysel")
        # ring rotate strobes (active low), one per pair of ring words; four forms of the same value
        # per pair of ring words a shift and a hold register (four forms of the same value and its complement)
        sa_t = [DReg(1, f"sa_t{g}") for g in range(4)]
        sa_c = [DReg(1, f"sa_c{g}") for g in range(4)]
        fin = R1("fin")
        ld = R1("ld")                                      # xw loads xc at the end of this cycle
        rq = R1("rq")                                      # an X request is issued this cycle
        wq = R1("wq")                                      # a W request is issued this cycle
        ppr = [DReg(7, f"ppr{c}") for c in range(N)]
        negr_r = DReg(1, "negr")
        negr = negr_r.q
        CH = (3, 3, 5)
        ach = [[DReg(n, f"acc{c}_{i}") for i, n in enumerate(CH)] for c in range(N)]
        kch = [[DReg(1, f"k{i}_{c}") for i in range(1, len(CH))] for c in range(N)]
        # accumulator clear, one register per column (four forms of the same value), no reset: clr2/clr3 hold
        # the clear for the second and third cycle after reset, when the pipeline in front has been flushed
        clrs = [DReg(1, f"clr_{c}") for c in range(N)]
        clr2 = Register(UInt(1), init=1, name="clr2")
        clr3 = Register(UInt(1), init=1, name="clr3")
        pc = Register(UInt(5), init=0, name="pc")          # X word in process: pass = pc[4], row = pc[3:1], half = pc[0]
        hold = R1("hold")                                  # a finished row is draining / waiting for its write
        dl = [R1(f"dl{i}") for i in range(4)]
        wpend = R1("wpend")
        done = R1("done")

        # ---------------- W channel ----------------
        w_req = wq
        wq <<= ~wq & ~wreq[4] & (~wreq[3] | t0done) & ~wout[1]
        io.rdw_req <<= w_req
        io.rdw_addr <<= cat(wreq[3], wreq[0:3])
        wreq <<= mux(w_req, (wreq + 1)[0:5], wreq)
        wout <<= mux(w_req & ~wv, (wout + 1)[0:2], mux(wv & ~w_req, (wout - 1)[0:2], wout))
        pc_is15 = pc[0] & pc[1] & pc[2] & pc[3] & ~pc[4]
        c1ok <<= c1ok | (pc_is15 & hold)

        # ---------------- processing control ----------------
        # the ring holds the pass's chunk: all its requests issued and none outstanding
        # registered (one cycle late). It falls in the cycle after c1ok rises, long before the write of the last
        # row of pass 0 can complete (wpend rises four cycles later), so pass 1 cannot start on the old value.
        # `go` is that registered ready and xw_v in one register: a word is waiting and its chunk is in the ring
        ready_d = mux(c1ok, t1done, t0done)
        # transfers B -> A: chunk 0 when it is complete, chunk 1 when it is complete and pass 0 has left ring A
        nout = ~wout[0] & ~wout[1] & ~wq
        xf_end = xf_act & xcnt[0] & xcnt[1] & xcnt[2]
        xf_go = ((wreq[3] | wreq[4]) & nout & ~t0done) | (c1ok & wreq[4] & nout & ~t1done)
        xf_nx = (xf_go & ~xf_act) | (xf_act & ~xf_end)
        xf_act <<= xf_nx
        xcnt_r.set(mux(xf_act, (xcnt + 1)[0:3], Const(0, UInt(3))))
        xsel.set(xf_act)
        t0done <<= t0done | xf_end
        t1done <<= t1done | (xf_end & t0done)
        go = R1("go")
        hi = step[0]
        last = fin
        pf = R1("pf")                                      # step 6 of a run (run is still high there)
        pf <<= step[0] & ~step[1] & step[2]
        fin <<= pf
        wr_fire = wpend & wrdy
        # (after done no X word arrives any more, so nothing can start)
        start = go & ~run & (~hold | wr_fire)
        cont = last & ~pc[0] & xc_v
        run_nx = start | (run & ~last) | cont
        run <<= run_nx
        # step + run; step is nonzero only while run, so the upper bits need no run term
        step <<= cat(step[0] ^ run, step[1] ^ step[0], step[2] ^ (step[0] & step[1]))
        prev <<= run & ~hi & xw[1]
        last_odd = last & pc[0]
        hold <<= (hold | last_odd) & ~wr_fire

        # ---------------- X channel ----------------
        cnt_ge2 = xout[1] | (xout[0] & (xc_v | xw_v)) | (xc_v & xw_v)
        cnt_ge3 = (xout[0] & xc_v & xw_v) | (xout[1] & (xc_v | xw_v))
        # one cycle ahead of the request: steps 5 and 6, so the request goes out in step 6 or 7 and its response
        # cannot land before xw has taken over xc
        early = run & step[2] & (step[0] ^ step[1]) & ~cnt_ge3
        x_req = rq
        rq <<= ~rq & ~xreq[5] & (~cnt_ge2 | early)
        io.rda_req <<= x_req
        io.rda_addr <<= xreq[0:4]
        xreq <<= mux(x_req, (xreq + 1)[0:6], xreq)
        xout <<= mux(x_req & ~av, (xout + 1)[0:2], mux(av & ~x_req, (xout - 1)[0:2], xout))

        move = ld
        fin_nx = pf
        ld_nx = (av | (xc_v & ~ld)) & (~(ld | (xw_v & ~fin)) | fin_nx)
        ld <<= ld_nx
        # reset-less one-hot selects of xw (their value in the first cycle only reaches xw)
        xs_ld, xs_sh = DReg(1, "xs_ld"), DReg(1, "xs_sh")
        xs_ha, xs_hb = DReg(1, "xs_ha"), DReg(1, "xs_hb")    # hold = ha & hb = not run_nx and not ld_nx
        xs_ld.set(ld_nx)
        # no shift in the last step of a word (pf is the cycle before it): the word is finished there, and it is
        # the only step in which a load can coincide with run
        # = run_nx and not pf: a start, a continuation, or a run that is before its step 6
        xs_sh.set(start | cont | (run & ~last & ~pf))
        xs_ha.set(~start & ~ld_nx)
        xs_hb.set(~((run & ~last) | cont))
        xc_r.set(io.rda_data, av)
        xc_v <<= av | (xc_v & ~move)
        xw_r.set((rep(xs_ld.q, 16) & xc) | (rep(xs_sh.q, 16) & cat(xw[2:16], Const(0, UInt(2))))
                 | (rep(xs_ha.q, 16) & rep(xs_hb.q, 16) & xw))
        xw_v <<= move | (xw_v & ~last)
        go <<= (move | (xw_v & ~last)) & ready_d

        # ---------------- stage 1: Booth controls, ring rotate ----------------
        b2, b1, b0 = xw[1], xw[0], prev
        d_one = b1 ^ b0
        d_two = (b2 & ~b1 & ~b0) | (~b2 & b1 & b0)
        sel_d = [run & ~hi & d_one, run & ~hi & d_two, run & hi & d_one, run & hi & d_two]
        neg_d = run & b2
        any_d = run & (d_one | d_two)
        for s in range(4):
            selp[s].set(sel_d[s])
            seln[s].set(~sel_d[s])
        negp.set(neg_d)
        negn.set(~neg_d)
        anyp.set(any_d)
        anyn.set(~any_d)
        rot_dv = run & hi
        # step[0] is high only while run; run implies xw_v and not hold
        forms = [rot_dv, hi, hi & xw_v, hi & ~hold]
        # W load: a response is written into ring word 7 at once; words 0..6 shift one cycle later, taking it over,
        # except after the last response of a chunk (all eight requested, one outstanding), which stays in word 7
        lastw = ~wreq[0] & ~wreq[1] & ~wreq[2] & wout[0] & ~wout[1]
        wsh = wv & ~lastw
        # a transfer runs only before chunk 1 is marked done, after eight requests, and never after done
        # (the strobes follow xf_act by one cycle; nothing reads or loads the rings until two cycles after its end)
        xforms = [xf_act, xf_act & ~t1done, xf_act & (wreq[3] | wreq[4]), xf_act & ~done]
        for g in range(4):
            sa_t[g].set(forms[g] | xf_act)
            sa_c[g].set(~(forms[g] | xf_act))
            sb_t[g].set(xforms[g] | wsh)
            sb_c[g].set(~(xforms[g] | wsh))
        for k in range(8):
            nxt = ring[k + 1].q if k < 7 else mux(xsel.q, ringb[0].q, ring[0].q)
            ring[k].set((rep(sa_t[k // 2].q, 16) & nxt) | (rep(sa_c[k // 2].q, 16) & ring[k].q))
        for k in range(7):
            ringb[k].set((rep(sb_t[k // 2].q, 16) & ringb[k + 1].q) | (rep(sb_c[k // 2].q, 16) & ringb[k].q))
        ringb[7].set(io.rdw_data, wv)

        # ---------------- stage 2: partial products; stage 3: chunked accumulators ----------------
        head = ring[0].q
        negr_r.set(negp.q)
        clr_d = wr_fire | clr2
        clr_e = (wpend & wrdy & ~run) | clr2               # no run while a write is pending
        clrs[0].set(clr_d)
        clrs[1].set(~clr_d)
        clrs[2].set(clr_e)
        clrs[3].set(~clr_e)
        nclrs = [~clrs[0].q, clrs[1].q, ~clrs[2].q, clrs[3].q]
        clr2 <<= clr3
        clr3 <<= Const(0, UInt(1))
        for c in range(N):
            if c < 2:
                sel_c, neg_c, any_c = [r.q for r in selp], negp.q, anyp.q
            else:
                sel_c, neg_c, any_c = [~r.q for r in seln], ~negn.q, ~anyn.q
            ppr[c].set(booth_bits(head[4 * c:4 * c + 4], sel_c, neg_c, any_c))
            p = ppr[c].q
            sg = p[6]
            pb = [p[i] if i < 6 else sg for i in range(WA)]
            lo = 0
            for i, n in enumerate(CH):
                cin = negr if i == 0 else kch[c][i - 1].q
                if i == len(CH) - 1:
                    # top chunk: + sign extension (0 or -1) + carry = increment, decrement or hold
                    a = ach[c][i].q
                    inc, dec = cin & ~sg, sg & ~cin
                    bits, all1, all0 = [], None, None
                    for b in range(n):
                        t = (inc | dec) if b == 0 else ((inc & all1) | (dec & all0))
                        bits.append((a[b] ^ t) & nclrs[c])
                        all1 = a[b] if b == 0 else (all1 & a[b])
                        all0 = ~a[b] if b == 0 else (all0 & ~a[b])
                    ach[c][i].set(cat(*bits))
                    break
                si = cat(cin, ach[c][i].q) + cat(cin, *pb[lo:lo + n])      # (chunk + pp chunk + cin) << 1
                ach[c][i].set(si[1:n + 1] & rep(nclrs[c], n))
                if i < len(CH) - 1:
                    kch[c][i].set(si[n + 1])
                lo += n

        # ---------------- write / sequencing ----------------
        dl[0] <<= last_odd
        for i in range(1, 4):
            dl[i] <<= dl[i - 1]
        wpend <<= dl[3] | (wpend & ~wr_fire)
        pc_inc = (last & ~pc[0]) | wr_fire
        # pc + pc_inc: bit 0 is set by the end of an even word and cleared by the write, which is the only event
        # that advances the row/pass bits
        pc <<= cat(pc[0] ^ pc_inc, mux(wr_fire, (pc[1:5] + 1)[0:4], pc[1:5]))
        is31 = R1("is31")                                  # pc == 31: the write in flight is the last one
        is31 <<= is31 | (pc_inc & ~pc[0] & pc[1] & pc[2] & pc[3] & pc[4])
        done <<= done | (wr_fire & is31)

        io.wr_valid <<= wpend
        io.wr_addr <<= cat(pc[4], pc[1:4])
        io.wr_data <<= cat(*[cat(*[a.q for a in ach[c]]) for c in range(N)])
        io.done <<= done


def build():
    return AccelCachedW3().to_netlist(MODULE, with_clock=True, with_reset=True)


if __name__ == "__main__":
    build().to_verilog_file("design.v")
