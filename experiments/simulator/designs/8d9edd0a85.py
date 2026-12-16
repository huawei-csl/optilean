"""noc_router: stop-and-wait reads with forward priority (window 10), slotted writes.

Read channel (window 8 at the router's ports, 10 where the core sees it): at most one own request in flight per
channel; a request that arrives for forwarding always has priority and is never stored; the own request goes out in
the first cycle in which nothing arrives and nothing of its own is in flight (the cycle its response arrives counts
as free), in the cycle it is issued if it can be.  Two waiting requests in a shift register that shifts on every
request; a thermometer count (w1, w2) says where the oldest is.  A link without a request is zero in tag and
address, so the own request is ORed onto the link.  With two requests waiting none is in flight (C1), which the
send and count logic uses (dc).

Write channel: a free-running Johnson phase (period 4), the same in all routers; in the slot (phase 0) a router
sends an offered write, otherwise it forwards.  The writes of a row travel one link apart.

`never`: the thermometer code never reads "two wait, none waits" (w2 & ~w1).  Outputs marked with wrst / orst are
ORed (or ANDed) with that signal, which is 0 in every reachable state: the function is unchanged and the mapped
gates are cheaper.  Configuration of this design: CFG below.
"""
from __future__ import annotations

from dataclasses import dataclass

from spire import IORecord, Input, Output, UInt

MODULE = "noc_router"


@dataclass(frozen=True)
class RouterCfg:
    a: int = 4       # address width
    dw: int = 16     # read word
    yw: int = 44     # write word
    hop: int = 2     # hop tag


def io_record(cfg: RouterCfg) -> IORecord:
    a, dw, yw, h = cfg.a, cfg.dw, cfg.yw, cfg.hop
    return IORecord(
        c_rda_req=Input(UInt(1)), c_rda_addr=Input(UInt(a)), c_rdw_req=Input(UInt(1)), c_rdw_addr=Input(UInt(a)),
        c_wr_valid=Input(UInt(1)), c_wr_addr=Input(UInt(a)), c_wr_data=Input(UInt(yw)),
        c_rda_valid=Output(UInt(1)), c_rda_data=Output(UInt(dw)), c_rdw_valid=Output(UInt(1)),
        c_rdw_data=Output(UInt(dw)), c_wr_ready=Output(UInt(1)),
        xq_i_valid=Input(UInt(1)), xq_i_hop=Input(UInt(h)), xq_i_addr=Input(UInt(a)),
        xq_o_valid=Output(UInt(1)), xq_o_hop=Output(UInt(h)), xq_o_addr=Output(UInt(a)),
        xr_i_valid=Input(UInt(1)), xr_i_hop=Input(UInt(h)), xr_i_data=Input(UInt(dw)),
        xr_o_valid=Output(UInt(1)), xr_o_hop=Output(UInt(h)), xr_o_data=Output(UInt(dw)),
        wq_i_valid=Input(UInt(1)), wq_i_hop=Input(UInt(h)), wq_i_addr=Input(UInt(a)),
        wq_o_valid=Output(UInt(1)), wq_o_hop=Output(UInt(h)), wq_o_addr=Output(UInt(a)),
        wr_i_valid=Input(UInt(1)), wr_i_hop=Input(UInt(h)), wr_i_data=Input(UInt(dw)),
        wr_o_valid=Output(UInt(1)), wr_o_hop=Output(UInt(h)), wr_o_data=Output(UInt(dw)),
        yw_i_valid=Input(UInt(1)), yw_i_hop=Input(UInt(h)), yw_i_addr=Input(UInt(a)), yw_i_data=Input(UInt(yw)),
        yw_o_valid=Output(UInt(1)), yw_o_hop=Output(UInt(h)), yw_o_addr=Output(UInt(a)), yw_o_data=Output(UInt(yw)),
    )


from spire import Component, UInt
from spire.expr import Const, Register, cat, fit_width, mux



class Router(Component):
    def __init__(self, cfg: RouterCfg = RouterCfg(), *, phase: str = "johnson", wmerge: str = "mux",
                 qmerge: str = "mux", stray: bool = False, fifo: str = "shift", inv: tuple = (0, 0), hop_or: bool = False,
                 cinv: tuple = (0, 0, 0), pinv: tuple = (0, 0), enc: str = "a",
                 forms: tuple = (0, 0, 0, 0, 0, 0, 0), dc: int = 0, wrst: int = 0, qrst: int = 0,
                 finit: tuple = (0, 0), orst: tuple = (0, 0, 0, 0, 0), yrst: tuple = (0, 0), never: str = "", never2: str = "", nores: int = 0, pform: int = 0, rz: int = 0, xf: int = 0, mf: int = 0):
        self.cfg = cfg
        self.fifo, self.inv, self.hop_or = fifo, inv, hop_or
        self.cinv, self.pinv, self.enc = cinv, pinv, enc
        self.forms = forms                                    # equivalent ways to write the same logic
        self.dc = dc                                          # use what holds in every reachable state (model_check.py)
        # While rst is high every register of the harness is held in reset and takes nothing, so what the router
        # drives then is free.  wrst / qrst: drive the write / request payload to all-ones (1) or all-zeros (2)
        # during reset.  finit: reset value of the two request slots (their content is not used before it is written).
        self.wrst, self.qrst, self.finit = wrst, qrst, finit
        self.yrst = yrst                                      # the same for the two tag bits of a write
        self.orst = orst                                      # the same for: write valid, wr_ready, request tag bits 0, 1, response tag bit 1
        from spire.expr import Wire
        self.rst_w = Wire(UInt(1), name="rst_seen")           # driven with the framework reset in build_variant
        self.phase, self.wmerge, self.qmerge, self.stray = phase, wmerge, qmerge, stray
        self.nores = nores
        self.pform = pform
        self.rz = rz
        self.xf = xf
        self.mf = mf
        self.never, self.never2 = never, (never2 or never)
        self.nv, self.w2s, self.w1s, self.h3 = {}, {}, {}, {}
        self.rst_w2 = Wire(UInt(1), name="rst_seen2")
        self.io = io_record(cfg)
        self.elaborate()

    def read_channel(self, p: str):
        c, io = self.cfg, self.io
        port = lambda name: getattr(io, name)
        core = f"c_rd{'a' if p == 'x' else 'w'}"

        def drive(name: str, value) -> None:
            out = port(name)
            if name.endswith("q_o_addr"):
                value = self.in_reset(value, self.qrst, c.a)
            if name.endswith("q_o_hop") and (self.orst[2] or self.orst[3]):
                value = cat(self.in_reset(value[0], self.orst[2], 1), self.in_reset(value[1], self.orst[3], 1))
            if name.endswith("r_o_hop") and len(self.orst) > 4 and self.orst[4]:
                value = cat(value[0], self.in_reset(value[1], self.orst[4], 1))
            out <<= value

        c_req, c_addr = port(f"{core}_req") == 1, port(f"{core}_addr")
        qi_v, qi_h, qi_a = port(f"{p}q_i_valid") == 1, port(f"{p}q_i_hop"), port(f"{p}q_i_addr")
        ri_v, ri_h, ri_d = port(f"{p}r_i_valid") == 1, port(f"{p}r_i_hop"), port(f"{p}r_i_data")

        if self.nores:
            r0 = Register(UInt(c.a), name=f"{p}_f0", reset=False) if self.nores & 1 else Register(UInt(c.a), init=self.finit[0], name=f"{p}_f0")
            r1 = Register(UInt(c.a), name=f"{p}_f1", reset=False) if self.nores & 2 else Register(UInt(c.a), init=self.finit[1], name=f"{p}_f1")
        else:
            r0 = Register(UInt(c.a), init=self.finit[0], name=f"{p}_f0")      # the older of two waiting requests
            r1 = Register(UInt(c.a), init=self.finit[1], name=f"{p}_f1")      # the latest request
        f0 = ~r0 if self.inv[0] else r0                       # (a register may hold the complement of the address)
        f1 = ~r1 if self.inv[1] else r1
        # control state (a register may hold the complement of its value; all values are 0 after reset)
        rw1 = Register(UInt(1), init=self.cinv[1], name=f"{p}_w1")       # w1: at least one request waits
        rw2 = Register(UInt(1), init=self.cinv[2], name=f"{p}_w2")       # w2: two wait
        rbusy = Register(UInt(1), init=self.cinv[0], name=f"{p}_busy")   # busy: an own request is in flight
        busy = ~rbusy if self.cinv[0] else rbusy
        s1 = ~rw1 if self.cinv[1] else rw1
        s2 = ~rw2 if self.cinv[2] else rw2
        if self.enc == "a":
            w1, w2 = s1, s2
        else:                                                 # s1: exactly one waits, s2: two wait
            w1, w2 = s1 | s2, s2

        h0, h1 = ri_h[0], ri_h[1]
        F = self.forms
        hz = (ri_h == 0) if F[0] else ~(h0 | h1)
        mine = ri_v & hz
        drive(f"{core}_valid", mine)
        drive(f"{core}_data", ri_d)
        if self.stray:
            # a response is forwarded even when it is this tile's own: with its tag wrapped to 3 it would be taken
            # four tiles further on, and a line has four tiles, so it leaves the line untaken
            drive(f"{p}r_o_valid", port(f"{p}r_i_valid"))
        else:
            drive(f"{p}r_o_valid", ri_v & ~hz)
        drive(f"{p}r_o_hop", fit_width(ri_h - 1, UInt(c.hop)) if F[1] else cat(~h0, ~(h1 ^ h0)))   # hop - 1
        drive(f"{p}r_o_data", ri_d)

        free = ~busy | mine                                   # nothing in flight after this cycle's response
        hav = w1 | c_req
        ok = free & hav                                      # an own request could go
        send = ok & ~qi_v
        if self.fifo == "old0":
            own = mux(w1, f0, c_addr)
        elif F[2]:
            own = mux(w1, mux(w2, f0, f1), c_addr)
        else:
            own = mux(w2, f0, mux(w1, f1, c_addr))
        drive(f"{p}q_o_valid", (qi_v | send) if F[3] else (qi_v | ok))
        if self.qmerge == "mux":
            drive(f"{p}q_o_hop", mux(qi_v, cat(~qi_h[0], qi_h[1] ^ qi_h[0]), Const(0, UInt(c.hop))))
            drive(f"{p}q_o_addr", mux(qi_v, qi_a, own))
        elif self.qmerge == "or":
            # a flit that arrives for forwarding has a tag of at most 2 (the line has 4 tiles): + 1 without a carry XOR
            hi = (qi_h[1] | qi_h[0]) if self.hop_or else (qi_h[1] ^ qi_h[0])
            drive(f"{p}q_o_hop", cat(qi_v & ~qi_h[0], hi))
            drive(f"{p}q_o_addr", qi_a | mux(send, own, Const(0, UInt(c.a))))
        elif self.qmerge in ("s2", "s3", "s4", "s7", "s8"):
            z = Const(0, UInt(c.a))
            hi = (qi_h[1] | qi_h[0]) if self.hop_or else (qi_h[1] ^ qi_h[0])
            drive(f"{p}q_o_hop", cat(qi_v & ~qi_h[0], hi))
            if self.qmerge == "s2":
                drive(f"{p}q_o_addr", mux(send, own, qi_a))
            elif self.qmerge == "s3":
                drive(f"{p}q_o_addr", mux(qi_v, qi_a, mux(send, own, z)))
            elif self.qmerge == "s4":
                drive(f"{p}q_o_addr", qi_a | mux(w2, mux(send, f0, z), mux(w1, mux(send, f1, z), mux(send, c_addr, z))))
            elif self.qmerge == "s7":
                drive(f"{p}q_o_addr", mux(qi_v, qi_a, mux(ok, own, z)))
            elif self.qmerge == "s8":
                g = mux(ok, own, z)
                drive(f"{p}q_o_addr", (qi_a | g) & mux(qi_v, qi_a, g))
        elif self.qmerge in ("h2", "h3", "h4", "h5", "h6", "h7"):
            z = Const(0, UInt(c.a))
            hi = (qi_h[1] | qi_h[0]) if self.hop_or else (qi_h[1] ^ qi_h[0])
            drive(f"{p}q_o_hop", cat(qi_v & ~qi_h[0], hi))
            # with two waiting nothing is in flight, so the older one goes as soon as no flit arrives for forwarding
            s0 = (w2 & ~qi_v) if self.dc & 1 else (send & w2)
            s1, sc = send & w1 & ~w2, send & ~w1
            t0, t1, tc = mux(s0, f0, z), mux(s1, f1, z), mux(sc, c_addr, z)
            if self.qmerge == "h2":
                drive(f"{p}q_o_addr", (t0 | t1) | (tc | qi_a))
            elif self.qmerge == "h3":
                drive(f"{p}q_o_addr", (t0 | qi_a) | (t1 | tc))
            elif self.qmerge == "h5":
                drive(f"{p}q_o_addr", ((t0 | t1) | tc) | qi_a)
            elif self.qmerge == "h6":
                drive(f"{p}q_o_addr", ((qi_a | tc) | t1) | t0)
            elif self.qmerge == "h7":
                drive(f"{p}q_o_addr", ((qi_a | t0) | tc) | t1)
            else:
                drive(f"{p}q_o_addr", (t1 | qi_a) | (t0 | tc))
        elif self.qmerge == "hot":
            z = Const(0, UInt(c.a))
            drive(f"{p}q_o_hop", cat(qi_v & ~qi_h[0], qi_h[1] ^ qi_h[0]))
            drive(f"{p}q_o_addr", qi_a | mux(send & w2, f0, z) | mux(send & w1 & ~w2, f1, z) | mux(send & ~w1, c_addr, z))
        else:
            raise ValueError(self.qmerge)

        self.nv[p] = w2 & ~w1                              # never true (thermometer code)
        self.w2s[p], self.w1s[p] = w2, w1
        self.h3[p] = qi_h[1] & qi_h[0]                     # never true: no request arrives with tag 3
        x = ((w2 | w1) & (w2 | c_req)) if F[4] else (w2 | (w1 & c_req))
        if self.xf == 1: x = mux(c_req, w1, w2)
        if self.xf == 2: x = w2 ^ (w1 & c_req)
        if self.xf == 3: x = (w2 | c_req) & w1
        if self.xf == 4: x = w2 | c_req & w1 & ~busy
        if self.xf == 5: x = mux(w1, w2 | c_req, w2)
        if self.fifo == "old0":
            # f0 holds the oldest waiting request, f1 the one behind it
            r0 <<= mux(send, mux(w2, f1, c_addr), mux(w1, f0, c_addr))
            r1 <<= mux(c_req, c_addr, f1)
        else:
            a1 = ~c_addr if self.inv[1] else c_addr
            a0 = ~f1 if self.inv[0] else f1
            E = mux(c_req, Const(15, UInt(c.a)), Const(0, UInt(c.a))); NE = ~E
            def MX(a, q, mf):
                if mf == 0: return mux(c_req, a, q)
                if mf == 1: return (E & a) | (NE & q)
                if mf == 2: return (NE | a) & (E | q)
                if mf == 3: return ~((E & ~a) | (NE & ~q))
                if mf == 4: return ~((NE | ~a) & (E | ~q))
                if mf == 5: return q ^ (E & (a ^ q))
                if mf == 6: return ~(~(E & a) & ~(NE & q))
                if mf == 7: return mux(c_req, a, mux(c_req, a, q))
                if mf == 8: return (a & q) | (E & a) | (NE & q)
                if mf == 9: return (a | q) & ((E & a) | (NE & q))
            n1v = MX(a1, r1, self.mf % 10)
            n0v = MX(a0, r0, self.mf // 10)
            rz = self.rz
            if rz:
                zb = self.rst_w
                ZZ = mux(zb, Const(15, UInt(c.a)), Const(0, UInt(c.a))); NZ = mux(zb, Const(0, UInt(c.a)), Const(15, UInt(c.a)))
                if rz % 3 == 1: n1v = n1v | ZZ
                if rz % 3 == 2: n1v = n1v & NZ
                if (rz // 3) % 3 == 1: n0v = n0v | ZZ
                if (rz // 3) % 3 == 2: n0v = n0v & NZ
            r1 <<= n1v
            r0 <<= n0v
        # a second request can only come to wait when nothing is in flight after this cycle (C1), so the one that
        # waits is sent unless a flit arrives for forwarding
        n2 = (qi_v & x) if self.dc & 2 else (~send & x)
        if self.enc == "a":
            n1 = (hav & (~send | x)) if F[5] else (x | (~send & hav))
        else:
            n1 = (~w1 & c_req & ~send) | (s1 & ~(c_req ^ send)) | (w2 & send)
        nb = ((busy & ~mine) | send) if F[6] else (~free | send)
        rw2 <<= ~n2 if self.cinv[2] else n2
        rw1 <<= ~n1 if self.cinv[1] else n1
        rbusy <<= ~nb if self.cinv[0] else nb

    def nsig(self):
        if not self.never:
            return self.rst_w
        self.nuse = getattr(self, 'nuse', 0) + 1
        return self.rst_w

    def payload(self, yi, cw, slot, width):
        pf = self.pform
        zc = Const(0, UInt(width)); ones = Const((1 << width) - 1, UInt(width))
        sc = mux(slot, cw, zc)
        if pf == 0:
            return self.in_reset(yi | sc, self.wrst, width)
        zb = self.rst_w
        Z = mux(zb, ones, zc); NZ = mux(zb, zc, ones)
        if pf == 1: return (yi & NZ) | sc
        if pf == 2: return mux(zb, cw, yi | sc)
        if pf == 3: return yi | mux(slot & ~zb, cw, zc)
        if pf == 4: return mux(zb, ~cw, yi | sc)
        if pf == 5: return (yi | Z) | sc
        if pf == 6: return yi | mux(slot, cw | Z, zc)
        if pf == 8: return mux(slot, cw, yi) | Z
        if pf == 9: return mux(slot, cw | Z, yi)
        if pf == 10: return mux(slot, cw, yi | Z)
        if pf == 11: return (yi ^ sc) | Z
        if pf == 12: return mux(zb, ~yi, yi | sc)
        if pf == 13: return mux(zb, yi & cw, yi | sc)
        if pf == 14: return (yi | sc) & NZ
        if pf == 15: return mux(slot, cw, yi) & NZ
        if pf == 16: return (yi & NZ) | (sc & NZ)
        if pf == 17: return mux(slot, cw & NZ, yi)
        if pf == 18: return mux(slot, cw, yi & NZ)
        if pf == 19: return ~(~(yi | sc) | Z)
        if pf == 20: return mux(zb, ~(yi | sc), yi | sc)
        raise ValueError(pf)

    def in_reset(self, value, mode: int, width: int):
        r = self.rst_w if (width > 1 or self.never2 == self.never) else self.rst_w2
        if mode == 1:
            return value | mux(r, Const((1 << width) - 1, UInt(width)), Const(0, UInt(width)))
        if mode == 2:
            return value & mux(r, Const(0, UInt(width)), Const((1 << width) - 1, UInt(width)))
        return value

    def elaborate(self):
        self.elaborate0()
        if self.never:
            T = {'x': lambda: self.nv['x'], 'w': lambda: self.nv['w'], 'xw': lambda: self.nv['x'] | self.nv['w'],
                 'and': lambda: self.nv['x'] & self.nv['w'],
                 'hx': lambda: self.h3['x'], 'hw': lambda: self.h3['w'], 'hxw': lambda: self.h3['x'] | self.h3['w'],
                 'hand': lambda: self.h3['x'] & self.h3['w'],
                 'x3': lambda: self.nv['x'] & self.w2s['w'], 'w3': lambda: self.nv['w'] & self.w2s['x'],
                 'x3n': lambda: self.nv['x'] & ~self.w1s['w'], 'w3n': lambda: self.nv['w'] & ~self.w1s['x'],
                 'a2': lambda: (self.w2s['x'] & self.w2s['w']) & ~(self.w1s['x'] | self.w1s['w']),
                 'a3': lambda: (self.w2s['x'] & ~self.w1s['x']) & (self.w2s['w'] & ~self.w1s['w'])}
            self.rst_w <<= T[self.never]()
            if self.never2 != self.never:
                self.rst_w2 <<= T[self.never2]()

    def elaborate0(self):
        c, io = self.cfg, self.io
        if self.wmerge == "cool":
            slot = None
        elif self.phase == "johnson":
            # Johnson counter (a, b): 00 01 11 10 ...; either register may hold the complement
            ra = Register(UInt(1), init=self.pinv[0], name="pa")
            rb = Register(UInt(1), init=self.pinv[1], name="pb")
            pa = ~ra if self.pinv[0] else ra
            pb = ~rb if self.pinv[1] else rb
            ra <<= pb if self.pinv[0] else ~pb
            rb <<= ~pa if self.pinv[1] else pa
            slot = ~pa & ~pb
        elif self.phase == "ring3":
            # a ring of period 4 with the slot in a register of its own (held as its complement, so the register's
            # inverting output is the slot itself): slot -> a -> b -> none -> slot
            rs = Register(UInt(1), init=1, name="ps")
            ra = Register(UInt(1), init=0, name="pa")
            rb = Register(UInt(1), init=0, name="pb")
            slot = ~rs
            rs <<= slot | ra | rb
            ra <<= slot
            rb <<= ra
            pb = ~slot & ~ra                                  # phases 2 and 3: the high tag bit of a forwarded write
        else:
            ph = Register(UInt(2), init=0, name="ph")
            ph <<= fit_width(ph + 1, UInt(2))
            slot = ph == 0

        self.read_channel("x")
        self.read_channel("w")

        if self.wmerge == "cool":
            # no common phase: a router accepts a write when no write arrives for forwarding and its own last write
            # is at least 4 cycles old.  Every router then sends at most once in any 4 cycles, so of any 4 cycles in
            # a row at most 3 bring a flit of the (at most 3) routers to the west: ready is low for at most 3 + 3
            # cycles in a row.  An accepted write is never delayed: stored after distance + 1 cycles.
            cnt = Register(UInt(2), init=0, name="cool")
            idle = ~(cnt[0] | cnt[1])
            ready = idle & ~(io.yw_i_valid == 1)
            take = ready & (io.c_wr_valid == 1)
            cnt <<= mux(take, Const(3, UInt(2)), mux(idle, Const(0, UInt(2)), cat(~cnt[0], cnt[1] & cnt[0])))
            z = lambda w: Const(0, UInt(w))
            io.c_wr_ready <<= ready
            io.yw_o_valid <<= take | (io.yw_i_valid == 1)
            hi = (io.yw_i_hop[1] | io.yw_i_hop[0]) if self.hop_or else (io.yw_i_hop[1] ^ io.yw_i_hop[0])
            io.yw_o_hop <<= cat((io.yw_i_valid == 1) & ~io.yw_i_hop[0], hi)
            io.yw_o_addr <<= io.yw_i_addr | mux(take, io.c_wr_addr, z(c.a))
            io.yw_o_data <<= io.yw_i_data | mux(take, io.c_wr_data, z(c.yw))
            return
        io.c_wr_ready <<= self.in_reset(slot, self.orst[1], 1)
        if self.wmerge == "mux":
            io.yw_o_valid <<= mux(slot, io.c_wr_valid, io.yw_i_valid)
            io.yw_o_hop <<= mux(slot, Const(0, UInt(c.hop)), cat(~io.yw_i_hop[0], io.yw_i_hop[1] ^ io.yw_i_hop[0]))
            io.yw_o_addr <<= mux(slot, io.c_wr_addr, io.yw_i_addr)
            io.yw_o_data <<= mux(slot, io.c_wr_data, io.yw_i_data)
        elif self.wmerge == "orph":
            # as "orslot"; the tag of a forwarded write is taken from the phase: a write is sent with tag 0 in the
            # slot (phase 0) and is forwarded once per cycle, so in phase j it leaves with tag j.  Phases of the
            # Johnson counter (a, b): 00 10 11 01, so the high tag bit is b and the low one is 1 in phases 1 and 3,
            # where the arriving tag is even
            z = lambda w: Const(0, UInt(w))
            io.yw_o_valid <<= self.in_reset(io.yw_i_valid | mux(slot, io.c_wr_valid, z(1)), self.orst[0], 1)
            io.yw_o_hop <<= cat(self.in_reset(~slot & ~io.yw_i_hop[0], self.yrst[0], 1),
                                self.in_reset(pb, self.yrst[1], 1))
            io.yw_o_addr <<= self.payload(io.yw_i_addr, io.c_wr_addr, slot, c.a)
            io.yw_o_data <<= self.payload(io.yw_i_data, io.c_wr_data, slot, c.yw)
        elif self.wmerge == "orslot":
            # as "or", gated with the slot alone: a flit that arrives in the slot cycle left the west end of the row as
            # the constant 0 and was only forwarded since (no tile is 4 links away), so it is 0 in all its bits; a
            # flit sent in a slot without an offered write is not valid and is never merged with another
            z = lambda w: Const(0, UInt(w))
            io.yw_o_valid <<= io.yw_i_valid | mux(slot, io.c_wr_valid, z(1))
            hi = (io.yw_i_hop[1] | io.yw_i_hop[0]) if self.hop_or else (io.yw_i_hop[1] ^ io.yw_i_hop[0])
            io.yw_o_hop <<= cat((io.yw_i_valid == 1) & ~io.yw_i_hop[0], hi)
            io.yw_o_addr <<= io.yw_i_addr | mux(slot, io.c_wr_addr, z(c.a))
            io.yw_o_data <<= io.yw_i_data | mux(slot, io.c_wr_data, z(c.yw))
        elif self.wmerge == "or":
            # every flit that is not valid is 0 in all its bits (inputs at the end of a line and link registers after
            # reset are 0, and this router keeps it so): merging is an OR
            take = slot & (io.c_wr_valid == 1)
            z = lambda w: Const(0, UInt(w))
            io.yw_o_valid <<= take | (io.yw_i_valid == 1)
            hi = (io.yw_i_hop[1] | io.yw_i_hop[0]) if self.hop_or else (io.yw_i_hop[1] ^ io.yw_i_hop[0])
            io.yw_o_hop <<= cat((io.yw_i_valid == 1) & ~io.yw_i_hop[0], hi)
            io.yw_o_addr <<= io.yw_i_addr | mux(take, io.c_wr_addr, z(c.a))
            io.yw_o_data <<= io.yw_i_data | mux(take, io.c_wr_data, z(c.yw))
        else:
            raise ValueError(self.wmerge)


def build_variant(**kw):
    comp = Router(RouterCfg(), **kw)
    net = comp.to_netlist(MODULE, with_clock=True, with_reset=True)
    if (comp.wrst or comp.qrst or any(comp.orst) or any(comp.yrst)) and not comp.never:
        comp.rst_w <<= net.rst                                # the framework reset, read as a signal
        net.collect_signals()
    return net


WORST_CYCLES = 10
CFG = {'wmerge': 'orph', 'qmerge': 'h2', 'stray': True, 'hop_or': True, 'enc': 'a', 'inv': (1, 0), 'cinv': (1, 0, 0), 'pinv': (0, 0), 'dc': 3, 'wrst': 1, 'qrst': 0, 'orst': (0, 0, 2, 1, 0), 'yrst': (2, 0), 'never': 'a2', 'nores': 3, 'forms': (0, 0, 0, 0, 0, 0, 0), 'pform': 5, 'finit': (15, 0), 'xf': 5}


def build():
    return build_variant(**CFG)
