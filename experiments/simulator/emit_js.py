"""A Spire netlist as JavaScript: one function per design that computes a clock cycle.

The emitter walks the lowered netlist that Spire's own simulator evaluates (`spire.simulator`) and writes, for every
expression node, one JavaScript statement with the same meaning. Values are BigInt bit patterns of the node's width,
as the simulator's are Python ints. Nothing here knows a particular design.

    emit(netlist, name) -> JavaScript source of an object
        { name, inputs: [[name, width]...], outputs: [...], regs: [[name, width, init, noReset]...],
          step(S, I, O) }
    step reads the registers S and the inputs I (arrays of BigInt, in the listed order, without clk and rst), writes
    the outputs O of this cycle and replaces S by the registers after the clock edge.

Reset is not an input here: `regs` gives every register's reset value, and the caller starts from it. A register
without reset has no reset value (`noReset`), and the caller chooses its start value.
"""
from __future__ import annotations

import json
import runpy

from spire.expr import Concat, Const, Op1, Op2, Resize, Signal, Slice, Ternary, WIRE_LIKE_KINDS
from spire.memory import _ArrayIndex
from spire.simulator import Simulator, _resize_bits, _to_unsigned


def _lit(v: int) -> str:
    return f"{v}n" if v < 10 else f"0x{v:x}n"


def _mask(w: int) -> str:
    return _lit((1 << w) - 1)


class Emitter:
    def __init__(self, netlist):
        self.sim = Simulator(netlist)                # its lists of inputs, outputs and registers; nothing is run
        m = self.sim.m
        skip = {id(m.clk)} if m.with_clock else set()
        if m.with_reset:
            skip.add(id(m.rst))
            self.rst = m.rst
        else:
            self.rst = None
        self.inputs = [s for s in self.sim.inputs if id(s) not in skip]
        self.outputs = list(self.sim.outputs)
        self.regs = list(self.sim.regs)
        if self.sim.mems:
            raise NotImplementedError("memories are not translated")
        self.lines: list[str] = []
        self.memo: dict[int, str] = {}
        self.n = 0
        self.in_idx = {id(s): k for k, s in enumerate(self.inputs)}
        self.reg_idx = {id(s): k for k, s in enumerate(self.regs)}

    # ---- helpers: JavaScript text for the simulator's helpers -------------------------------------------------
    def tmp(self, text: str) -> str:
        name = f"t{self.n}"
        self.n += 1
        self.lines.append(f"const {name}={text};")
        return name

    @staticmethod
    def signed(v: str, w: int) -> str:               # the integer a w-bit pattern stands for, as _to_signed
        if w == 0:
            return "0n"
        s = _lit(1 << (w - 1))
        return f"(({v}^{s})-{s})"

    def resize(self, v: str, fw: int, tw: int, signed: bool) -> str:      # as _resize_bits; v is already < 2^fw
        if tw == fw:
            return v
        if tw < fw:
            return f"({v}&{_mask(tw)})"
        if signed:
            return f"({self.signed(v, fw)}&{_mask(tw)})"
        return v

    def integer(self, e, v: str) -> str:              # the integer an operand stands for, by its own signedness
        return self.signed(v, e.typ.width) if e.typ.signed else v

    # ---- expressions ----------------------------------------------------------------------------------------------
    def visit(self, e) -> str:
        key = id(e)
        if key in self.memo:
            return self.memo[key]
        r = self._visit(e)
        self.memo[key] = r
        return r

    def _visit(self, e) -> str:
        if isinstance(e, Const):
            return _lit(_to_unsigned(e.value, e.typ.width))
        if isinstance(e, _ArrayIndex):
            raise NotImplementedError("memory read")
        if isinstance(e, Signal):
            return self.signal(e)
        tw = e.typ.width
        if isinstance(e, Op1):
            if e.op != "~":
                raise NotImplementedError(f"unary {e.op}")
            return self.tmp(f"~{self.visit(e.a)}&{_mask(tw)}")
        if isinstance(e, Op2):
            return self.op2(e, tw)
        if isinstance(e, Ternary):
            sel = self.visit(e.sel)
            a = self.resize(self.visit(e.a), e.a.typ.width, tw, e.a.typ.signed)
            b = self.resize(self.visit(e.b), e.b.typ.width, tw, e.b.typ.signed)
            return self.tmp(f"{sel}!==0n?{a}:{b}")
        if isinstance(e, Concat):
            parts, shift = [], 0
            for p in e.parts:
                v = self.visit(p)
                parts.append(v if shift == 0 else f"({v}<<{shift}n)")
                shift += p.typ.width
            return self.tmp(f"({'|'.join(parts)})&{_mask(tw)}")
        if isinstance(e, Slice):
            a = self.visit(e.a)
            return self.tmp(f"({a}>>{e.lsb}n)&{_mask(tw)}" if e.lsb else f"{a}&{_mask(tw)}")
        if isinstance(e, Resize):
            if e.typ.width != e.to_width:
                raise NotImplementedError("a Resize whose type differs from its width")
            return self.tmp(self.resize(self.visit(e.a), e.a.typ.width, e.to_width, e.a.typ.signed))
        raise NotImplementedError(type(e).__name__)

    def op2(self, e, tw: int) -> str:
        op, a, b = e.op, self.visit(e.a), self.visit(e.b)
        aw, bw = e.a.typ.width, e.b.typ.width
        if op in ("&", "|", "^"):
            return self.tmp(f"({a}{op}{b})&{_mask(tw)}")
        if op == "nand":
            return self.tmp(f"~({a}&{b})&{_mask(tw)}")
        if op in ("+", "-"):
            ar = self.resize(a, aw, tw, e.a.typ.signed)
            br = self.resize(b, bw, tw, e.b.typ.signed)
            return self.tmp(f"({ar}{op}{br})&{_mask(tw)}")
        if op == "*":
            return self.tmp(f"({self.integer(e.a, a)}*{self.integer(e.b, b)})&{_mask(tw)}")
        if op == "<<":
            return self.tmp(f"{b}>={tw}n?0n:({a}<<{b})&{_mask(tw)}")
        if op == ">>":
            return self.tmp(f"({a}>>{b})&{_mask(tw)}")
        if op in ("==", "!=", "<", "<=", ">", ">="):
            js = {"==": "===", "!=": "!=="}.get(op, op)
            return self.tmp(f"{self.integer(e.a, a)}{js}{self.integer(e.b, b)}?{_lit(_to_unsigned(1, tw))}:0n")
        raise NotImplementedError(f"binary {op}")

    def signal(self, s) -> str:
        if self.rst is not None and s is self.rst:
            raise NotImplementedError("the design reads its reset as a signal")
        if id(s) in self.in_idx:
            return f"i{self.in_idx[id(s)]}"
        if s.kind == "reg":
            return f"r{self.reg_idx[id(s)]}"
        if s.kind in WIRE_LIKE_KINDS:
            if s._driver is None:
                if s._no_emit_drive:
                    return "0n"
                raise ValueError(f"signal {s.name} has no driver")
            d = s._driver
            v = self.resize(self.visit(d), d.typ.width, s.typ.width, d.typ.signed)
            return v if v.isidentifier() or v.endswith("n") and not v.startswith("(") else self.tmp(v)
        raise NotImplementedError(f"signal kind {s.kind}")

    # ---- the design -----------------------------------------------------------------------------------------------
    def emit(self, name: str) -> str:
        outs = [self.visit(o) for o in self.outputs]
        nxt = []
        for r in self.regs:
            d = r._driver
            if d is None:
                raise ValueError(f"register {r.name} has no next-state assignment")
            nxt.append(self.resize(self.visit(d), d.typ.width, r.typ.width, d.typ.signed))
        regs = []
        for r in self.regs:
            init = 0
            if not r._no_reset and r._init is not None:
                bits = self.sim._eval_expr_bits(r._init)
                init = _resize_bits(bits, r._init.typ.width, r.typ.width, r._init.typ.signed)
            regs.append([r.name, r.typ.width, str(init), bool(r._no_reset)])
        head = [f"const {','.join(f'r{k}=S[{k}]' for k in range(len(self.regs)))};" if self.regs else "",
                f"const {','.join(f'i{k}=I[{k}]&{_mask(s.typ.width)}' for k, s in enumerate(self.inputs))};"
                if self.inputs else ""]
        tail = [f"O[{k}]={v};" for k, v in enumerate(outs)] + [f"S[{k}]={v};" for k, v in enumerate(nxt)]
        body = "\n".join(x for x in head + self.lines + tail if x)
        meta = {"name": name, "inputs": [[s.name, s.typ.width] for s in self.inputs],
                "outputs": [[s.name, s.typ.width] for s in self.outputs], "regs": regs}
        return ("{" + ",".join(f"{json.dumps(k)}:{json.dumps(v)}" for k, v in meta.items())
                + ",step(S,I,O){\n" + body + "\n}}")


def emit(netlist, name: str) -> str:
    return Emitter(netlist).emit(name)


def load_netlist(design_py):
    """Elaborate one bundled Spire design."""
    return runpy.run_path(str(design_py))["build"]()
