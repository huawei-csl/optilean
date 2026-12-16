"""noc_router candidates: stop-and-wait reads with forward priority, time-slotted writes.

Read channel (window 8 at the router's ports, 10 where the core sees it)
    A router has at most ONE own request in flight per channel (stop-and-wait). A forwarded request always has
    priority and is never stored; the router's own request goes out in the first cycle in which no request arrives
    for forwarding and nothing of its own is in flight (the cycle the response arrives counts as free).  The request
    is sent combinationally in the cycle it is issued if it can be.

    Why the window is 8.  A tile at distance k sends at most once per 2k+2 cycles (the round trip).  So the stream a
    tile at distance k sees for forwarding is, from each farther tile j, flits at least 2j+2 cycles apart, and they are
    never delayed on the way:  k=3 sees none, k=2 runs of at most 1, k=1 at most 2, k=0 at most 3.  The head request
    is eligible in the cycle it becomes the oldest outstanding one (its issue, or the previous response), waits at
    most that run and takes 2k+2 cycles:  8, 7, 6, 5 cycles for k = 3, 2, 1, 0.

    Storage: two waiting requests (C1 allows two outstanding and both can be blocked), kept in a 2-stage shift
    register that shifts on every request; the count of waiting requests says where the oldest is.

Write channel (ready every 4th cycle, stored within 4 cycles)
    Fixed slots as in the starting point: a free-running period-4 phase, the same in all routers.  In the slot a
    router sends an offered write, in the other cycles it forwards.  The flits of a row travel one link apart.
"""
from __future__ import annotations

from spire import Component, UInt
from spire.expr import Const, Register, cat, fit_width, mux

from rt_common import MODULE, RouterCfg, io_record


class Router(Component):
    def __init__(self, cfg: RouterCfg = RouterCfg(), *, phase: str = "johnson", wmerge: str = "mux",
                 qmerge: str = "mux"):
        self.cfg = cfg
        self.phase, self.wmerge, self.qmerge = phase, wmerge, qmerge
        self.io = io_record(cfg)
        self.elaborate()

    def read_channel(self, p: str):
        c, io = self.cfg, self.io
        port = lambda name: getattr(io, name)
        core = f"c_rd{'a' if p == 'x' else 'w'}"

        def drive(name: str, value) -> None:
            out = port(name)
            out <<= value

        c_req, c_addr = port(f"{core}_req") == 1, port(f"{core}_addr")
        qi_v, qi_h, qi_a = port(f"{p}q_i_valid") == 1, port(f"{p}q_i_hop"), port(f"{p}q_i_addr")
        ri_v, ri_h, ri_d = port(f"{p}r_i_valid") == 1, port(f"{p}r_i_hop"), port(f"{p}r_i_data")

        f0 = Register(UInt(c.a), init=0, name=f"{p}_f0")      # the older of two waiting requests
        f1 = Register(UInt(c.a), init=0, name=f"{p}_f1")      # the latest request
        w1 = Register(UInt(1), init=0, name=f"{p}_w1")        # at least one request waits
        w2 = Register(UInt(1), init=0, name=f"{p}_w2")        # two wait
        busy = Register(UInt(1), init=0, name=f"{p}_busy")    # an own request is in flight

        h0, h1 = ri_h[0], ri_h[1]
        hz = ~(h0 | h1)
        mine = ri_v & hz
        drive(f"{core}_valid", mine)
        drive(f"{core}_data", ri_d)
        drive(f"{p}r_o_valid", ri_v & ~hz)
        drive(f"{p}r_o_hop", cat(~h0, ~(h1 ^ h0)))            # hop - 1
        drive(f"{p}r_o_data", ri_d)

        free = ~busy | mine                                   # nothing in flight after this cycle's response
        have = w1 | c_req
        ok = free & have                                      # an own request could go
        send = ok & ~qi_v
        own = mux(w2, f0, mux(w1, f1, c_addr))
        drive(f"{p}q_o_valid", qi_v | ok)
        if self.qmerge == "mux":
            drive(f"{p}q_o_hop", mux(qi_v, cat(~qi_h[0], qi_h[1] ^ qi_h[0]), Const(0, UInt(c.hop))))
            drive(f"{p}q_o_addr", mux(qi_v, qi_a, own))
        elif self.qmerge == "or":
            drive(f"{p}q_o_hop", cat(qi_v & ~qi_h[0], qi_h[1] ^ qi_h[0]))
            drive(f"{p}q_o_addr", qi_a | mux(send, own, Const(0, UInt(c.a))))
        else:
            raise ValueError(self.qmerge)

        f1 <<= mux(c_req, c_addr, f1)
        f0 <<= mux(c_req, f1, f0)
        x = w2 | (w1 & c_req)
        w2 <<= ~send & x
        w1 <<= x | (~send & have)
        busy <<= ~free | send

    def elaborate(self):
        c, io = self.cfg, self.io
        if self.phase == "johnson":
            pa = Register(UInt(1), init=0, name="pa")
            pb = Register(UInt(1), init=0, name="pb")
            pa <<= ~pb
            pb <<= pa
            slot = ~pa & ~pb
        else:
            ph = Register(UInt(2), init=0, name="ph")
            ph <<= fit_width(ph + 1, UInt(2))
            slot = ph == 0

        self.read_channel("x")
        self.read_channel("w")

        io.c_wr_ready <<= slot
        if self.wmerge == "mux":
            io.yw_o_valid <<= mux(slot, io.c_wr_valid, io.yw_i_valid)
            io.yw_o_hop <<= mux(slot, Const(0, UInt(c.hop)), cat(~io.yw_i_hop[0], io.yw_i_hop[1] ^ io.yw_i_hop[0]))
            io.yw_o_addr <<= mux(slot, io.c_wr_addr, io.yw_i_addr)
            io.yw_o_data <<= mux(slot, io.c_wr_data, io.yw_i_data)
        elif self.wmerge == "or":
            # every flit that is not valid is 0 in all its bits (inputs at the end of a line and link registers after
            # reset are 0, and this router keeps it so): merging is an OR
            take = slot & (io.c_wr_valid == 1)
            z = lambda w: Const(0, UInt(w))
            io.yw_o_valid <<= take | (io.yw_i_valid == 1)
            io.yw_o_hop <<= cat((io.yw_i_valid == 1) & ~io.yw_i_hop[0], io.yw_i_hop[1] ^ io.yw_i_hop[0])
            io.yw_o_addr <<= io.yw_i_addr | mux(take, io.c_wr_addr, z(c.a))
            io.yw_o_data <<= io.yw_i_data | mux(take, io.c_wr_data, z(c.yw))
        else:
            raise ValueError(self.wmerge)


def build_variant(**kw):
    return Router(RouterCfg(), **kw).to_netlist(MODULE, with_clock=True, with_reset=True)
