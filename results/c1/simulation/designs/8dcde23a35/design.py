"""accel_core, variant `stream2p`: two-pass streaming core with a radix-4 Booth digit-serial datapath.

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


def add_cin(a, b, cin, width):
    """a + b + cin as ONE adder: ({a,1} + {b,cin}) >> 1."""
    s = cat(Const(1, UInt(1)), a) + cat(cin, b)
    return s[1:width + 1]


class AccelStream2P(Component):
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
        one1, zero1 = Const(1, UInt(1)), Const(0, UInt(1))
        av, wv, wrdy = io.rda_valid, io.rdw_valid, io.wr_ready

        # ---------------- state ----------------
        ring = [Register(UInt(16), init=0, name=f"ring{k}") for k in range(8)]
        wreq = Register(UInt(5), init=0, name="wreq")      # W requests issued (0..16)
        wl = Register(UInt(5), init=0, name="wl")          # W words loaded (0..16)
        wout = Register(UInt(2), init=0, name="wout")      # W requests outstanding
        xreq = Register(UInt(6), init=0, name="xreq")      # X requests issued (0..32)
        xout = Register(UInt(2), init=0, name="xout")      # X requests outstanding
        xc = Register(UInt(16), init=0, name="xc")
        xc_v = Register(UInt(1), init=0, name="xc_v")
        xw = Register(UInt(16), init=0, name="xw")
        xw_v = Register(UInt(1), init=0, name="xw_v")
        step = Register(UInt(3), init=0, name="step")
        prev = Register(UInt(1), init=0, name="prev")
        acc = [Register(UInt(WA), init=0, name=f"acc{c}") for c in range(N)]
        pc = Register(UInt(5), init=0, name="pc")          # X word in process: pass = pc[4], row = pc[3:1], half = pc[0]
        wpend = Register(UInt(1), init=0, name="wpend")
        done = Register(UInt(1), init=0, name="done")

        # ---------------- W channel ----------------
        pc_is15 = (pc[0] & pc[1] & pc[2] & pc[3] & ~pc[4])
        chunk1_ok = pc[4] | (pc_is15 & wpend)
        w_req = ~wreq[4] & (~wreq[3] | chunk1_ok) & ~wout[1]
        io.rdw_req <<= w_req
        io.rdw_addr <<= cat(wreq[3], wreq[0:3])
        wreq <<= mux(w_req, (wreq + 1)[0:5], wreq)
        wl <<= mux(wv, (wl + 1)[0:5], wl)
        wout <<= mux(w_req & ~wv, (wout + 1)[0:2], mux(wv & ~w_req, (wout - 1)[0:2], wout))

        # ---------------- processing control ----------------
        ready = mux(pc[4], wl[4], wl[3])
        fire = xw_v & ready & ~wpend & ~done
        hi = step[0]
        last = fire & step[0] & step[1] & step[2]
        wr_fire = wpend & wrdy

        # ---------------- X channel ----------------
        cnt_ge2 = xout[1] | (xout[0] & (xc_v | xw_v)) | (xc_v & xw_v)
        x_req = ~xreq[5] & ~cnt_ge2
        io.rda_req <<= x_req
        io.rda_addr <<= xreq[0:4]
        xreq <<= mux(x_req, (xreq + 1)[0:6], xreq)
        xout <<= mux(x_req & ~av, (xout + 1)[0:2], mux(av & ~x_req, (xout - 1)[0:2], xout))

        move = xc_v & (~xw_v | last)
        xc <<= mux(av, io.rda_data, xc)
        xc_v <<= mux(av, one1, mux(move, zero1, xc_v))
        xw <<= mux(move, xc, mux(fire, cat(xw[2:16], Const(0, UInt(2))), xw))
        xw_v <<= mux(move, one1, mux(last, zero1, xw_v))
        step <<= mux(fire, (step + 1)[0:3], step)
        prev <<= mux(fire, mux(hi, zero1, xw[1]), prev)

        # ---------------- W ring ----------------
        rot = fire & hi
        shift = wv | rot
        for k in range(8):
            nxt = ring[k + 1] if k < 7 else mux(wv, io.rdw_data, ring[0])
            ring[k] <<= mux(shift, nxt, ring[k])

        # ---------------- datapath: four Booth digit-serial MACs ----------------
        b2, b1, b0 = xw[1], xw[0], prev
        d_one = b1 ^ b0
        d_two = (b2 & ~b1 & ~b0) | (~b2 & b1 & b0)
        sel = [~hi & d_one, ~hi & d_two, hi & d_one, hi & d_two]
        neg = b2
        head = ring[0]
        for c in range(N):
            pp = booth_pp(head[4 * c:4 * c + 4], sel, neg)
            s = add_cin(acc[c], pp, neg, WA)
            acc[c] <<= mux(wr_fire, Const(0, UInt(WA)), mux(fire, s, acc[c]))

        # ---------------- write / sequencing ----------------
        pc_inc = (last & ~pc[0]) | wr_fire
        pc <<= mux(pc_inc, (pc + 1)[0:5], pc)
        wpend <<= mux(last & pc[0], one1, mux(wr_fire, zero1, wpend))
        pc_is31 = pc[0] & pc[1] & pc[2] & pc[3] & pc[4]
        done <<= done | (wr_fire & pc_is31)

        io.wr_valid <<= wpend
        io.wr_addr <<= cat(pc[4], pc[1:4])
        io.wr_data <<= cat(*acc)
        io.done <<= done


def build():
    return AccelStream2P().to_netlist(MODULE, with_clock=True, with_reset=True)


if __name__ == "__main__":
    build().to_verilog_file("design.v")
