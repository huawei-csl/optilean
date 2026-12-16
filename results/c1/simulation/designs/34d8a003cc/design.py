"""accel_core, variant `stream2p_fast`: the two-pass streaming core with a pipelined, chunked-carry datapath.

Same schedule as `stream2p`; the datapath is cut for a short clock period:
  stage 0  X digit sequencer (xw shifts two bits per cycle), registered `run`;
  stage 1  registered Booth controls (sel/neg) and a registered ring-rotate strobe;
  stage 2  registered partial products (8 bits per column);
  stage 3  accumulators split into 4/4/3-bit chunks with saved carries between the chunks (two flush cycles resolve
           them before the word is offered for writing).

Y word (r, j) = sum_k X(r,k) * W(k, chunk j).  One pass per output chunk j:
  - the 8 W words of chunk j are loaded into an 8-word shift ring (no addressing, no read mux);
  - the 16 X words are streamed through a 2-word buffer (capture xc, working xw); every X element is consumed in two
    cycles (two Booth digits), each cycle adds {0, +-w, +-2w} << {0, 2} of the ring's head word to four accumulators;
    the ring rotates once per X element;
  - after the two X words of a row the four accumulators are the Y word, written directly from the accumulators.
X is read twice (once per pass); nothing but one W chunk and two X words is ever stored.

Credits: an X request is issued only while outstanding + buffered words < 2, a W request only while fewer than 2 are
outstanding, so at most 2 requests per channel are outstanding in any environment. wr_valid is a register and does
not depend on wr_ready.
"""
from __future__ import annotations

from spire import Component, IORecord, Input, Output, UInt
from spire.expr import Const, Register, cat, mux

MODULE = "accel_core"
N, W, WA = 4, 4, 11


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
    """As booth_pp, but only the 7 distinct low bits and the sign (the upper bits all equal the sign)."""
    wb = [w[i] for i in range(4)]

    def wext(n):
        return None if n < 0 else wb[min(n, 3)]

    bits = []
    for i in range(7):
        terms = [sel[s] & wext(i - s) for s in range(4) if wext(i - s) is not None]
        bits.append(or_all(terms) ^ neg)
    bits.append((anysel & wb[3]) ^ neg)
    return cat(*bits)


def add_cin(a, b, cin, width):
    """a + b + cin as ONE adder: ({a,1} + {b,cin}) >> 1."""
    s = cat(Const(1, UInt(1)), a) + cat(cin, b)
    return s[1:width + 1]


class AccelStream2PFast(Component):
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
        ring = [Register(UInt(16), init=0, name=f"ring{k}") for k in range(8)]
        rot_d = R1("rot_d")
        wreq = Register(UInt(5), init=0, name="wreq")      # W requests issued (0..16)
        wl = Register(UInt(5), init=0, name="wl")          # W words loaded (0..16)
        wout = Register(UInt(2), init=0, name="wout")      # W requests outstanding
        c1ok = R1("c1ok")                                  # chunk 1 may be requested (the ring is free)
        xreq = Register(UInt(6), init=0, name="xreq")      # X requests issued (0..32)
        xout = Register(UInt(2), init=0, name="xout")      # X requests outstanding
        xc = Register(UInt(16), init=0, name="xc")
        xc_v = R1("xc_v")
        xw = Register(UInt(16), init=0, name="xw")
        xw_v = R1("xw_v")
        run = R1("run")
        step = Register(UInt(3), init=0, name="step")
        prev = R1("prev")
        sel = [R1(f"sel{s}") for s in range(4)]
        neg = R1("neg")
        anysel = R1("anysel")
        fin = R1("fin")
        ld = R1("ld")                                      # xw loads xc at the end of this cycle
        rq = R1("rq")                                      # an X request is issued this cycle
        wq = R1("wq")                                      # a W request is issued this cycle
        ppr = [Register(UInt(8), init=0, name=f"ppr{c}") for c in range(N)]
        negr = R1("negr")
        a0 = [Register(UInt(4), init=0, name=f"acc{c}_0") for c in range(N)]
        a1 = [Register(UInt(4), init=0, name=f"acc{c}_1") for c in range(N)]
        a2 = [Register(UInt(3), init=0, name=f"acc{c}_2") for c in range(N)]
        k1 = [R1(f"k1_{c}") for c in range(N)]
        k2 = [R1(f"k2_{c}") for c in range(N)]
        clr = R1("clr")
        pc = Register(UInt(5), init=0, name="pc")          # X word in process: pass = pc[4], row = pc[3:1], half = pc[0]
        hold = R1("hold")                                  # a finished row is draining / waiting for its write
        dl = [R1(f"dl{i}") for i in range(4)]
        wpend = R1("wpend")
        done = R1("done")

        # ---------------- W channel ----------------
        w_req = wq
        wq <<= ~wq & ~wreq[4] & (~wreq[3] | c1ok) & ~wout[1]
        io.rdw_req <<= w_req
        io.rdw_addr <<= cat(wreq[3], wreq[0:3])
        wreq <<= mux(w_req, (wreq + 1)[0:5], wreq)
        wl <<= mux(wv, (wl + 1)[0:5], wl)
        wout <<= mux(w_req & ~wv, (wout + 1)[0:2], mux(wv & ~w_req, (wout - 1)[0:2], wout))
        pc_is15 = pc[0] & pc[1] & pc[2] & pc[3] & ~pc[4]
        c1ok <<= c1ok | (pc_is15 & hold)

        # ---------------- processing control ----------------
        ready = mux(c1ok, wl[4], wl[3])
        hi = step[0]
        last = fin
        fin <<= run & ~step[0] & step[1] & step[2]
        wr_fire = wpend & wrdy
        start = xw_v & ready & ~run & ~done & (~hold | wr_fire)
        cont = last & ~pc[0] & xc_v
        run <<= start | (run & ~last) | cont
        step <<= (step + run)[0:3]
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
        fin_nx = run & ~step[0] & step[1] & step[2]
        ld <<= (av | (xc_v & ~ld)) & (~(ld | (xw_v & ~fin)) | fin_nx)
        xc <<= mux(av, io.rda_data, xc)
        xc_v <<= av | (xc_v & ~move)
        xw <<= mux(move, xc, mux(run, cat(xw[2:16], Const(0, UInt(2))), xw))
        xw_v <<= move | (xw_v & ~last)

        # ---------------- stage 1: Booth controls, ring rotate ----------------
        b2, b1, b0 = xw[1], xw[0], prev
        d_one = b1 ^ b0
        d_two = (b2 & ~b1 & ~b0) | (~b2 & b1 & b0)
        sel[0] <<= run & ~hi & d_one
        sel[1] <<= run & ~hi & d_two
        sel[2] <<= run & hi & d_one
        sel[3] <<= run & hi & d_two
        neg <<= run & b2
        anysel <<= run & (d_one | d_two)
        rot_d <<= run & hi
        shift = wv | rot_d
        for k in range(8):
            nxt = ring[k + 1] if k < 7 else mux(wv, io.rdw_data, ring[0])
            ring[k] <<= mux(shift, nxt, ring[k])

        # ---------------- stage 2: partial products; stage 3: chunked accumulators ----------------
        head = ring[0]
        negr <<= neg
        clr <<= wr_fire
        nclr = ~clr
        for c in range(N):
            ppr[c] <<= booth_bits(head[4 * c:4 * c + 4], sel, neg, anysel)
            p = ppr[c]
            sg = p[7]
            s0 = cat(negr, a0[c]) + cat(negr, p[0:4])                       # (a0 + p_lo + negr) << 1
            a0[c] <<= s0[1:5] & rep(nclr, 4)
            k1[c] <<= s0[5]
            s1 = cat(k1[c], a1[c]) + cat(k1[c], p[4:7], sg)
            a1[c] <<= s1[1:5] & rep(nclr, 4)
            k2[c] <<= s1[5]
            s2 = cat(k2[c], a2[c]) + cat(k2[c], sg, sg, sg)
            a2[c] <<= s2[1:4] & rep(nclr, 3)

        # ---------------- write / sequencing ----------------
        dl[0] <<= last_odd
        for i in range(1, 4):
            dl[i] <<= dl[i - 1]
        wpend <<= dl[3] | (wpend & ~wr_fire)
        pc_inc = (last & ~pc[0]) | wr_fire
        pc <<= mux(pc_inc, (pc + 1)[0:5], pc)
        pc_is31 = pc[0] & pc[1] & pc[2] & pc[3] & pc[4]
        done <<= done | (wr_fire & pc_is31)

        io.wr_valid <<= wpend
        io.wr_addr <<= cat(pc[4], pc[1:4])
        io.wr_data <<= cat(*[cat(a0[c], a1[c], a2[c]) for c in range(N)])
        io.done <<= done


def build():
    return AccelStream2PFast().to_netlist(MODULE, with_clock=True, with_reset=True)


if __name__ == "__main__":
    build().to_verilog_file("design.v")
