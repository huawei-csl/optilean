"""Router `noc_router` of the 4 x 4 array of `accel_core` tiles: forward priority and stop-and-wait, window 10.

Every tile holds one core and one router. The three memories sit on three sides of the array and every route is
straight, so a row or a column is a chain of four routers that ends in a memory port:

    X reads   requests travel west along the row, the words come back east          (port: west end of the row)
    W reads   requests travel north along the column, the words come back south     (port: north end of the column)
    Y writes  travel east along the row                                             (port: east end of the row)

The grid owns one register on every link. A flit carries a hop tag: a router sends its own request or write with
tag 0 and adds 1 to every flit it forwards; a response with tag 0 is its own, the others go on with the tag reduced
by 1. No router knows its position.

Read channel (X and W alike):

    forward priority   a flit from behind is always forwarded in the cycle it arrives; the router sends a request of
                       its own only in a cycle in which nothing arrives (so nothing is ever lost or stored on a link).
    stop and wait      at most one request of the tile is on its way (`busy`); the next one leaves in the cycle the
                       response arrives, or as soon as the link is free after that.
    bypass             a request of the core leaves in the cycle it is made when the router may send and none waits.
    two waiting slots  `f0` (oldest) and `f1`, count `n`; the core cannot be refused and keeps C1 (two outstanding).

    Why the window is 8 at the router's ports (10 behind the harness stage): the own sends of a tile at distance k
    are at least 2k + 2 >= 4 cycles apart, so of 4 - k consecutive cycles the link from behind (which carries the
    flits of the 3 - k tiles further out) is free at least once: a waiting request leaves within 3 - k cycles and
    its response is back 2k + 2 cycles later. The farthest tile is never blocked, and 2 * 3 + 2 = 8.

Write channel: fixed slots as in the starting point (a free-running 2-bit phase, all four tiles of a row send in
phase 0 and the flits travel in formation); `c_wr_ready` is high every fourth cycle, a write is stored within 4.

A link without a flit carries a zero payload (links reset to zero, the far end is constant zero, and every router
keeps it so), and a router sends only when nothing arrives: the own payload is ORed onto the link instead of
multiplexed.

The core-facing outputs depend only on registers and on the link inputs, never on the core's outputs of the same
cycle. Proof: `Spec.Correct 10` (Lean, by the gate).

usage: router.py [-o design.v]      (module name: noc_router)
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass

from spire import Component, IORecord, Input, Output, UInt
from spire.expr import Const, Register, cat, fit_width, mux

MODULE = "noc_router"
WORST_CYCLES = 10    # the window this router declares and proves (Spec.Correct 10): 8 at its own ports + the stage's 2


@dataclass(frozen=True)
class RouterCfg:
    a: int = 4       # address width of a word in X, W and Y (16 words each)
    dw: int = 16     # width of a read word (n*w)
    yw: int = 44     # width of a write word (n*w_acc)
    hop: int = 2     # width of the hop tag: chains of 4 routers


def io_record(cfg: RouterCfg) -> IORecord:
    """The frozen port list of the slot. Every candidate must declare exactly these ports."""
    a, dw, yw, h = cfg.a, cfg.dw, cfg.yw, cfg.hop
    return IORecord(
        # core side: the core's outputs ...
        c_rda_req=Input(UInt(1)), c_rda_addr=Input(UInt(a)), c_rdw_req=Input(UInt(1)), c_rdw_addr=Input(UInt(a)),
        c_wr_valid=Input(UInt(1)), c_wr_addr=Input(UInt(a)), c_wr_data=Input(UInt(yw)),
        # ... and the core's inputs
        c_rda_valid=Output(UInt(1)), c_rda_data=Output(UInt(dw)), c_rdw_valid=Output(UInt(1)),
        c_rdw_data=Output(UInt(dw)), c_wr_ready=Output(UInt(1)),
        # X reads: requests from the east neighbour and on to the west; responses from the west and on to the east
        xq_i_valid=Input(UInt(1)), xq_i_hop=Input(UInt(h)), xq_i_addr=Input(UInt(a)),
        xq_o_valid=Output(UInt(1)), xq_o_hop=Output(UInt(h)), xq_o_addr=Output(UInt(a)),
        xr_i_valid=Input(UInt(1)), xr_i_hop=Input(UInt(h)), xr_i_data=Input(UInt(dw)),
        xr_o_valid=Output(UInt(1)), xr_o_hop=Output(UInt(h)), xr_o_data=Output(UInt(dw)),
        # W reads: requests from the south neighbour and on to the north; responses from the north and on to the south
        wq_i_valid=Input(UInt(1)), wq_i_hop=Input(UInt(h)), wq_i_addr=Input(UInt(a)),
        wq_o_valid=Output(UInt(1)), wq_o_hop=Output(UInt(h)), wq_o_addr=Output(UInt(a)),
        wr_i_valid=Input(UInt(1)), wr_i_hop=Input(UInt(h)), wr_i_data=Input(UInt(dw)),
        wr_o_valid=Output(UInt(1)), wr_o_hop=Output(UInt(h)), wr_o_data=Output(UInt(dw)),
        # Y writes: from the west neighbour and on to the east
        yw_i_valid=Input(UInt(1)), yw_i_hop=Input(UInt(h)), yw_i_addr=Input(UInt(a)), yw_i_data=Input(UInt(yw)),
        yw_o_valid=Output(UInt(1)), yw_o_hop=Output(UInt(h)), yw_o_addr=Output(UInt(a)), yw_o_data=Output(UInt(yw)),
    )


class RouterGolden(Component):
    def __init__(self, cfg: RouterCfg = RouterCfg()):
        self.cfg = cfg
        self.io = io_record(cfg)
        self.elaborate()

    def read_channel(self, p: str, slot: UInt):
        """One read channel (p = "x" or "w"): forward priority, stop and wait, bypass; responses by hop tag."""
        c, io = self.cfg, self.io
        port = lambda name: getattr(io, name)
        core = f"c_rd{'a' if p == 'x' else 'w'}"              # the core's channel: c_rda (X) or c_rdw (W)

        def drive(name: str, value) -> None:
            out = port(name)
            out <<= value

        c_req, c_addr = port(f"{core}_req") == 1, port(f"{core}_addr")
        qi_v, qi_h, qi_a = port(f"{p}q_i_valid") == 1, port(f"{p}q_i_hop"), port(f"{p}q_i_addr")
        ri_v, ri_h, ri_d = port(f"{p}r_i_valid") == 1, port(f"{p}r_i_hop"), port(f"{p}r_i_data")

        f0 = Register(UInt(c.a), init=0, name=f"{p}_f0")      # oldest waiting request
        f1 = Register(UInt(c.a), init=0, name=f"{p}_f1")      # the one behind it
        n = Register(UInt(2), init=0, name=f"{p}_n")          # waiting requests: 0, 1 or 2

        busy = Register(UInt(1), init=0, name=f"{p}_busy")    # one request of this tile is on its way (stop and wait)
        n0, n1 = n[0], n[1]                                   # the count's bits: shallower logic than comparing it
        mine = ri_v & (ri_h == 0)                             # the response of this tile's oldest request
        sf = ~((busy[0] & ~mine) | qi_v)                        # may send: nothing on the way, and the link is free
        wait = n0 | n1
        sendb = sf & (wait | c_req)                           # the oldest waiting request, or the core's of this cycle
        drive(f"{p}q_o_valid", sendb | qi_v)
        drive(f"{p}q_o_hop", mux(sendb, Const(0, UInt(c.hop)), fit_width(qi_h + 1, UInt(c.hop))))
        drive(f"{p}q_o_addr", mux(sf & wait, f0, Const(0, UInt(c.a))) | mux(sf & ~wait & c_req, c_addr, Const(0, UInt(c.a))) | qi_a)

        drive(f"{core}_valid", mine)
        drive(f"{core}_data", ri_d)
        drive(f"{p}r_o_valid", ri_v & ~(ri_h == 0))
        drive(f"{p}r_o_hop", fit_width(ri_h - 1, UInt(c.hop)))
        drive(f"{p}r_o_data", ri_d)

        left1 = mux(sf, n1 & ~n0, ~n1 & n0)                   # one request waits after the send
        left0 = ~n1 & (sf | ~n0)                              # none waits after the send
        f0 <<= mux(left0, c_addr, Const(0, UInt(c.a))) | mux(~left0 & sf, f1, Const(0, UInt(c.a))) | mux(~left0 & ~sf, f0, Const(0, UInt(c.a)))
        f1 <<= mux(c_req, c_addr, Const(0, UInt(c.a))) | mux(~c_req, f1, Const(0, UInt(c.a)))
        push0 = c_req & ~(sf & ~wait)                         # a bypassed request does not wait
        n <<= mux(left0, mux(push0, Const(1, UInt(2)), Const(0, UInt(2))),
                  mux(left1, mux(c_req, Const(2, UInt(2)), Const(1, UInt(2))), Const(2, UInt(2))))
        busy <<= sendb | (busy[0] & ~mine)

    def elaborate(self):
        c, io = self.cfg, self.io
        ph = Register(UInt(2), init=0, name="ph")             # free-running, the same in every router
        ph <<= fit_width(ph + 1, UInt(2))
        slot = ph == 0

        self.read_channel("x", slot)
        self.read_channel("w", slot)

        # write channel: an offered write is sent in the sending slot, else the neighbour's flit is forwarded
        take = slot & (io.c_wr_valid == 1)
        io.c_wr_ready <<= slot
        io.yw_o_valid <<= take | (io.yw_i_valid == 1)
        io.yw_o_hop <<= mux(take, Const(0, UInt(c.hop)), fit_width(io.yw_i_hop + 1, UInt(c.hop)))
        # in a sending slot nothing arrives, and a link without a flit carries zeros: OR instead of a multiplexer
        io.yw_o_addr <<= mux(take, io.c_wr_addr, Const(0, UInt(c.a))) | io.yw_i_addr
        io.yw_o_data <<= mux(take, io.c_wr_data, Const(0, UInt(c.yw))) | io.yw_i_data


def build(cfg: RouterCfg = RouterCfg()):
    """Netlist with the framework clock and (asynchronous, active-high) reset, as the slot registers it."""
    return RouterGolden(cfg).to_netlist(MODULE, with_clock=True, with_reset=True)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("-o", "--out", default="design.v")
    a = ap.parse_args()
    build().to_verilog_file(a.out)
    print(f"wrote {a.out}: {MODULE}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
