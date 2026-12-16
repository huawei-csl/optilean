"""Generate the router slot, its fixed core and the array theorem."""
from __future__ import annotations

import json
import re
import shutil
import textwrap
from dataclasses import dataclass
from pathlib import Path
from types import SimpleNamespace

import gen_router as c6
from gen_benchmarks import FROZEN, PARAMS, RTLSCOUT_METRIC, bridge, fill, load_module, metric_setting, \
    metric_system
from env import D_BOUND, Shape, vectors_dat

HERE = Path(__file__).resolve().parent
SRC = HERE / "src" / "router_upset"
NAME, MODULE = "c7c_router_upset", "noc_router"
STAGE = c6.STAGE
# tb.sv's defaults (checked against its parameter list), as in gen_router.py; UPSET_PASSES (the harness's
# upset_passes): the runs with upsets that follow each fault-free array run when FLIPS is set.
UPSET_PASSES = 8
TB_DEFAULTS = {**c6.TB_DEFAULTS, "NPASS": "upset_passes"}
# The gate's further runs of tb.sv: more traffic, the array of 16 cores, and the array with one upset in one core and
# with one upset in every core.
CHECKS = [*c6.CHECKS, {"name": "upset", "args": ["-GCORES=1", "-GFLIPS=1"]},
          {"name": "upsets", "args": ["-GCORES=1", "-GFLIPS=16"]}]
@dataclass(frozen=True)
class Core:
    id: str
    bound: int
    bits: int
    t1: int
    transistors: int
    depth: int
    src: str
    instance: str


CORES = {NAME: Core("70518109ed", 1096, 504, 184, 23674, 44, "core_70518109ed", "array_70518109ed")}
# lean/array/: the array theorem (src/router_upset/, as written) behind the Lean files of the fixed core, which are
# its slot's spec (the contract C3) and its stored circuit and proof.
ARRAY = ["Supervisor.lean", "ArrayCompose.lean", "ArrayInstance.lean"]
CORE_RENAMES = c6.CORE_RENAMES
ARRAY_AUDIT = ["RouterArray.upset_array", "ArrayInstance.slot_array_upset", "ArrayInstance.slot_array",
               "ArrayInstance.golden_array"]

# Delay limit (ps) and core area (square micrometres) used by the paper.
TECH = {NAME: (478.17, 410.22)}


def tile(name: str) -> SimpleNamespace:
    """What the folder `name` takes from its core: the core, its slope, area and delay limit (in the cost's metric),
    the constants of a tile with one restart, the objective, the array theorem's statement, the core's Lean files and
    the harness."""
    k = CORES[name]
    slope, rest = divmod(k.bound - k.t1, D_BOUND - 1)
    assert rest == 0, f"the slope of the core {k.id} is not a whole number of cycles"
    delay_limit, area = TECH[name]
    upset_bound, upset_slope = 2 * k.bound + 2 * D_BOUND + 2, 2 * slope + 2
    objective = {"objective": "swacp",
                 "objective_constants": {"bound": upset_bound, "slope": upset_slope, "cap": D_BOUND,
                                         "area": {metric_system(): area}}}
    theorem = (f"ArrayInstance.slot_array_upset : Spec.Correct d_r m → RouterArray.DoneWithin "
               f"(fun r c => Supervisor.bound {k.bound} d_r (up r c)) (2 * d_r) m (tiles up)")
    lean = ["Interface.lean", "Spec.lean", f"D{k.id}_Circuit.lean", f"D{k.id}_Proof.lean"]
    return SimpleNamespace(name=name, core=k, slope=slope, area=area, delay_limit=delay_limit, upset_bound=upset_bound,
                           upset_slope=upset_slope, objective=objective, array_theorem=theorem, core_lean=lean,
                           harness={**c6.HARNESS_BASE, "core": k.id, "upset_passes": UPSET_PASSES})


def with_flips(v: str, bits: int) -> str:
    """The core's Verilog with two more inputs: in a cycle with `flip_en` high, register bit `flip_bit` takes the
    inverse of its next value at the clock edge that ends the cycle (registers in declaration order, bit 0 = LSB of
    the first register, as in the Lean bridge's `flipBit`). With `flip_en` low the core is the stored one."""
    regs = re.findall(r"^  reg +(?:\[(\d+):0\] )?(\w+);$", v, re.M)
    if v.count("    end else begin\n") != 1 or v.count("    end\n  end\nendmodule") != 1:
        raise SystemExit("the core's Verilog has not the one register block the instrumentation expects")
    head, rest = v.split("    end else begin\n")
    body, tail = rest.split("    end\n  end\nendmodule")
    lines = body.rstrip("\n").split("\n")
    if len(lines) != len(regs):
        raise SystemExit(f"{len(regs)} registers declared, {len(lines)} assigned")
    lo, out = 0, []
    for (hi, name), line in zip(regs, lines):
        w = int(hi or 0) + 1
        m = re.fullmatch(rf"      {name} <= (.+);", line)
        if not m:
            raise SystemExit(f"register {name}: unexpected assignment {line!r}")
        out.append(f"      {name} <= ({m[1]}) ^ flip_mask[{lo + w - 1}:{lo}];")
        lo += w
    if lo != bits:
        raise SystemExit(f"the core's registers have {lo} bits, CORES says {bits}")
    for old, new in (("module accel_core (clk, rst, ", "module accel_core (clk, rst, flip_en, flip_bit, "),
                     ("  input  rst;\n", "  input  rst;\n  input  flip_en;\n  input [15:0] flip_bit;\n"),
                     ("// Wires\n", f"// Wires\n  wire [{bits - 1}:0] flip_mask = flip_en ? ({bits}'d1 << flip_bit) : "
                                    f"{bits}'d0;\n")):
        if head.count(old) != 1:
            raise SystemExit(f"the core's Verilog has not exactly one {old!r}")
        head = head.replace(old, new)
    return head + "    end else begin\n" + "\n".join(out) + "\n    end\n  end\nendmodule" + tail


def core_lean(name: str, src: str = "core") -> str:
    """One Lean file of a fixed core (src/router_upset/<src>/) for lean/array/, with the modules of CORE_RENAMES
    renamed (the rule of gen_router.core_lean: only a plain reference is renamed, any other occurrence of the two
    names stops the generator)."""
    where = f"src/router_upset/{src}/lean/slot/{name}"
    lines = (SRC / src / "lean" / "slot" / name).read_text().split("\n")
    word = re.compile(r"(?<![\w'])(?:%s)(?![\w'])" % "|".join(CORE_RENAMES))
    for no, line in enumerate(lines):
        if any(new in line for new in CORE_RENAMES.values()):
            raise SystemExit(f"{where}:{no + 1}: a new name of CORE_RENAMES is already in use: {line}")

        def renamed(m: re.Match) -> str:
            before, after = line[:m.start()][-1:], line[m.end():]
            plain = (re.fullmatch(rf"(import|namespace|end) {m[0]}", line) or line.startswith("open ")
                     or re.match(r"\.[A-Za-z_]", after) or (before == "`" and after[:1] == "`"))
            if before in (".", "«") or not plain:
                raise SystemExit(f"{where}:{no + 1}: cannot tell what `{m[0]}` refers to in: {line}")
            return CORE_RENAMES[m[0]]
        lines[no] = word.sub(renamed, line)
    return "\n".join(lines)


def array_lean(arr: Path, semantics: Path, t: SimpleNamespace) -> list:
    """lean/array/: the core's Lean files (renamed) and the array theorem as written (Supervisor.lean and
    ArrayCompose.lean from src/router_upset/array/, ArrayInstance.lean from the core's instance folder); returns the
    module names."""
    k = t.core
    if (SRC / k.src / "lean" / "slot" / "SpireSemantics.lean").read_bytes() != semantics.read_bytes():
        raise SystemExit(f"src/router_upset/{k.src}/lean/slot/SpireSemantics.lean is not Spire's SpireSemantics.lean "
                         "(the core's stored proof was built with it)")
    arr.mkdir()
    modules = [CORE_RENAMES.get(f[:-5], f[:-5]) for f in t.core_lean]
    for f, m in zip(t.core_lean, modules):
        (arr / f"{m}.lean").write_text(core_lean(f, k.src))
    for f in ARRAY:
        shutil.copyfile(SRC / (k.instance if f == "ArrayInstance.lean" else "array") / f, arr / f)
    name, statement = t.array_theorem.split(" : ")               # the README's and metadata's line is the theorem's
    hyp, concl = statement.split(" → ")
    text = re.sub(r"\s+", " ", (arr / "ArrayInstance.lean").read_text())
    want = [f"theorem {name.split('.')[1]} ", f"(h : {hyp}) ", f" : {concl} := by"]
    circuit, proof = (arr / f"D{k.id}_Circuit.lean").read_text(), (arr / f"D{k.id}_Proof.lean").read_text()
    core_statement = (f"CoreSpec.Correct {k.bound} D{k.id}_Circuit.machine D{k.id}_Circuit.stateBits "
                      f"D{k.id}_Circuit.flipBit")
    if any(w not in text for w in want) or core_statement not in re.sub(r"\s+", " ", proof):
        raise SystemExit(f"src/router_upset/{k.instance}/ArrayInstance.lean or the core's proof does not state "
                         f"{t.array_theorem!r}")
    if f"def stateBits : Nat := {k.bits}\n" not in circuit:
        raise SystemExit(f"the circuit of the core {k.id} has not {k.bits} register bits (CORES)")
    return modules + [f[:-5] for f in ARRAY]


def testbench(t: SimpleNamespace) -> str:
    """tb.sv: src/router_upset/tb.sv, its defaults checked against the harness and the core's constants filled in,
    with the fixed core's Verilog behind it, instrumented for upsets."""
    tb, k = (SRC / "tb.sv").read_text(), t.core
    for param, key in TB_DEFAULTS.items():
        if not re.search(rf"parameter int (unsigned )?{param} = {t.harness[key]}\b", tb):
            raise SystemExit(f"src/router_upset/tb.sv: the default of {param} is not {t.harness[key]} "
                             f"(the harness's '{key}')")
    core = with_flips((SRC / k.src / f"accel_core_{k.id}.v").read_text(), k.bits)
    tb = fill(tb, {"CORE_BOUND": k.bound, "CORE_BITS": k.bits})
    return (f"{tb}\n// ---- the fixed core of the array runs: accel_core, design {k.id} (src/router_upset/{k.src}/), "
            f"with flip_en and flip_bit ----\n{core}")


def generate(out: Path, name: str = NAME) -> None:
    t, k = tile(name), CORES[name]
    sp = load_module(c6.SRC / "router.py", "starting_point_router")
    cfg = sp.RouterCfg()
    window = sp.WORST_CYCLES                                  # the window the starting point declares and proves
    statement = c6.STATEMENT.replace("<Circuit>", "GoldenCircuit").replace("<WORST_CYCLES>", str(window))
    out.mkdir(parents=True)
    v = {"D_BOUND": D_BOUND, "STAGE": STAGE, "SP_WINDOW": window, "NSEEDS": t.harness["seeds"],
         "NCYC": t.harness["cycles"], "NPASS": t.harness["upset_passes"]}
    (out / "description.md").write_text(fill((SRC / "description.md").read_text(), v))
    # cost_metric: a note for a reader, no code reads it (as in gen_router.py); the slot's cost is tile()'s objective.
    meta = {"name": name, "module_name": MODULE, "tb_module": "tb", "language": "spirehdl",
            "starting_point": "context/starting_point.py", "cost_metric": "system_area_cycles_product",
            "technology": "asap7", "target_delay": 500,
            "params": {**c6.GRID, "a": cfg.a, "dw": cfg.dw, "yw": cfg.yw, "hop": cfg.hop}, "harness": t.harness,
            "contract": {"name": "C7", "router_contract": "C6", "core_contract": "C3", "d_bound": D_BOUND,
                         "stage": STAGE, "credit_limit": 2, "starting_point_bound": window,
                         "upsets": "at most one register bit per core, any cycle; core registers only"},
            **metric_setting(),
            "cost": {"core": k.id, "core_bound": k.bound, "core_t1": k.t1, "core_slope": t.slope,
                     "core_transistors" if RTLSCOUT_METRIC is None else "core_area": t.area,
                     "core_t1_run": "c3_upset/tb.sv on the core with -GENV=0",
                     "upset_bound": t.upset_bound, "upset_slope": t.upset_slope},
            "lean": {"dir": "lean/slot", "frozen": FROZEN, **t.objective, "delay_limit": t.delay_limit,
                     "spec": c6.SPEC, "correct": c6.CORRECT, "statement": c6.STATEMENT,
                     "array_theorem": {"dir": "lean/array", "theorem": t.array_theorem, "core": k.id,
                                       "core_bound": k.bound},
                     "testbench_checks": [{**c, "max_cycles": "<WORST_CYCLES>"} for c in CHECKS],
                     "starting_point_proof": {"circuit": "GoldenCircuit.lean", "file": "GoldenCircuitProof.lean",
                                              "theorem": f"GoldenCircuitProof.implements : {statement}", **c6.PROOF}},
            "sim": {**t.objective, "delay_limit": t.delay_limit, "testbench_checks": [dict(c) for c in CHECKS]},
            "source": {"origin": "own design: noc_router, the router of the array of accel_core tiles, with upsets in "
                                 "the cores (proposal Sec. 21.11)",
                       "generator": "metadocuments/accel_contracts/gen_router_upset.py"}}
    (out / "metadata.json").write_text(json.dumps(meta, indent=2) + "\n")
    (out / "tb.sv").write_text(testbench(t))
    sh = Shape(PARAMS["T"], PARAMS["D"], PARAMS["DP"], PARAMS["n"], PARAMS["w"])    # the core's shape
    (out / "vectors.dat").write_text(vectors_dat(sh, t.harness["cases"], t.harness["seed"]))
    (out / "context").mkdir()
    shutil.copyfile(c6.SRC / "router.py", out / "context" / "starting_point.py")

    lean = out / "lean"; slot = lean / "slot"; slot.mkdir(parents=True)   # slot: the files of the slot's lean/
    for f in ("lean-toolchain", "lake-manifest.json"):
        shutil.copyfile(HERE / "src" / "lean" / f, lean / f)
    mine = lambda text: text.replace("GENERATED by gen_router.py", "GENERATED by gen_router_upset.py", 1)
    (slot / "Spec.lean").write_text(mine(c6.spec_lean()))
    (slot / "GoldenCircuitProof.lean").write_text(mine(c6.golden_proof_lean(statement)))
    (lean / "Audit.lean").write_text("import GoldenCircuitProof\n#print axioms GoldenCircuitProof.implements\n")
    audit = "".join(f"#print axioms {a}\n" for a in ARRAY_AUDIT)
    (lean / "AuditArray.lean").write_text(f"import ArrayInstance\n{audit}")
    shutil.copyfile(Path(bridge.__file__).parent / "SpireSemantics.lean", slot / "SpireSemantics.lean")
    libs = {"Accel": ("slot", [f[:-5] for f in [*FROZEN, "GoldenCircuit.lean", "GoldenCircuitProof.lean"]]),
            "AccelArray": ("array", array_lean(lean / "array", slot / "SpireSemantics.lean", t))}
    roots = lambda modules: textwrap.fill(f"roots := #[{', '.join('`' + m for m in modules)}]", width=120,
                                          initial_indent="  ", subsequent_indent="    ")
    (lean / "lakefile.lean").write_text("import Lake\nopen Lake DSL\n\npackage accel\n" + "".join(
        f"\n@[default_target]\nlean_lib {lib} where\n  srcDir := \"{src}\"\n{roots(modules)}\n"
        for lib, (src, modules) in libs.items()))
    net = sp.build(cfg)
    ports = bridge.netlist_ports(net)
    (slot / "Interface.lean").write_text(bridge.interface_to_lean(ports))
    opts = bridge.LeanExportOptions(namespace="GoldenCircuit", source_name=MODULE, ports=ports)
    (slot / "GoldenCircuit.lean").write_text(bridge.netlist_to_lean(net, options=opts))
