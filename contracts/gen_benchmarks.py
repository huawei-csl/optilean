"""Build the two core contracts using the original slot names and ASAP7 settings."""
from __future__ import annotations

import filecmp
import importlib.util
import json
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE / "src"
sys.path.insert(0, str(SRC))
from env import D_BOUND, OFF_CAP, Shape, vectors_dat  # noqa: E402

from spire.design_db.annotate import rtlscout_system  # noqa: E402
from spire.design_db.lean import bridge  # noqa: E402

PARAMS = {"T": 8, "D": 8, "DP": 8, "n": 4, "w": 4}
HARNESS = {"cases": 6, "seeds": 16, "seed": 1, "env": "contention", "d_bound": D_BOUND, "off_cap": OFF_CAP}
# The gate's further runs of tb.sv (-G overrides; spire-hdl's sim.testbench_checks and lean.testbench_checks): the
# three checked environments, `phases` with 2048 seeds per test case (12 288 runs).
ENV_CHECKS = [{"name": "adversary", "args": ["-GENV=2"]}, {"name": "slowest", "args": ["-GENV=3"]},
              {"name": "phases", "args": ["-GENV=4", "-GNSEEDS=2048"]}]
# RTLSCOUT_METRIC: None, area and delay are the gate's built-in transistor count and AIG depth. Or an RTLScout cost and
# its arguments (those of rtlscout.cost.make_cost_metric), e.g. {"name": "area", "technology": "asap7",
# "target_delay": 500}: the gate measures every design with it (spire-hdl's rtlscout_metric, one entry at the top
# level of a metadata.json for both arms; with keep_registers, as in c3_upset, the cost keeps the registers too, which
# the PPA costs such as "area" can). The router generators read it too.
RTLSCOUT_METRIC = {"name": "area", "technology": "asap7", "target_delay": 500}
FROZEN = ["SpireSemantics.lean", "Interface.lean", "Spec.lean"]   # frozen with the slot; Spire generates the first two
TASK_PROOF = ["AccelCircuit.lean", "AccelProof.lean"]
SIGMA = "{σ : Type} "

BENCHMARKS = {
    "c2_credit_bounded": {
        "title": "C2 with the credit limit of C1: at most 2 outstanding requests per read channel, bounded response "
                 "under BoundedFair 20, worst-case cycles",
        "contract": {"name": "C2", "credit_limit": 2, "d_bound": D_BOUND, "starting_point_bound": 1000},
        "contract_text": "c2_credit_bounded.md", "cost": "worst", "starting_point": "golden.py",
        "lean": {"spec": ["AccelTask.lean", "AccelCredit.lean", "AccelBounded.lean"],
                 "correct": f"def Correct {SIGMA}(B : Nat) (m : Machine Inputs Outputs σ) : Prop :=\n  "
                            "AccelCredit.CreditLimit 2 m ∧ AccelBounded.Contract B m",
                 "statement": "Spec.Correct <WORST_CYCLES> <Circuit>.machine",
                 "testbench_checks": [{**c, "max_cycles": "<WORST_CYCLES>"} for c in ENV_CHECKS],
                 "starting_point_proof": {"parts": TASK_PROOF + ["AccelCreditProof.lean", "AccelBoundedProof.lean"],
                                          "by": "⟨AccelCreditProof.golden_credit, "
                                                "AccelBoundedProof.golden_contract⟩"}},
    },
    "c3_upset": {
        "title": "C3, C1 and C2 under a single register upset; adds the err port",
        "contract": {"name": "C3", "credit_limit": 2, "d_bound": D_BOUND, "starting_point_bound": 1000,
                     "flips_per_run": 4},
        "contract_text": "c3_upset.md", "cost": "worst", "starting_point": "golden_dup.py",
        "sp_note": ("\nFor this contract every register of it is there twice, both copies loading the same value, "
                    "and `err` is high\nwhile a register and its copy differ: an upset is reported in its own cycle. "
                    "It is the simplest design that\nnever ends with a wrong `done`, at the cost of a second set of "
                    "registers and their comparison.\n"),
        "extra_ports": "| `err` | out | 1 | the core detected a fault and gives up (see the contract) |\n",
        "lean": {"spec": ["AccelTask.lean", "AccelCredit.lean", "AccelBounded.lean", "AccelUpset.lean"],
                 "correct": f"def Correct {SIGMA}(B : Nat) (m : Machine Inputs Outputs σ) (n : Nat) "
                            "(flipBit : σ → Nat → σ) : Prop :=\n  AccelUpset.Contract B m n flipBit",
                 "statement": "Spec.Correct <WORST_CYCLES> <Circuit>.machine <Circuit>.stateBits <Circuit>.flipBit",
                 "testbench_checks": [{**c, "max_cycles": "<WORST_CYCLES>"} for c in ENV_CHECKS],
                 "state_addressing": True, "keep_registers": True, "override_dir": "c3",
                 "starting_point_proof": {"parts": TASK_PROOF + ["AccelCreditProof.lean", "AccelBoundedProof.lean",
                                                                 "AccelUpsetProof.lean"],
                                          "by": "AccelUpsetProof.golden_contract"}},
    },
}


def load_module(path: Path, name: str):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec); sys.modules[name] = mod; spec.loader.exec_module(mod)
    return mod


def fill(text: str, values: dict) -> str:
    for k, v in values.items():
        text = text.replace(f"@@{k}@@", str(v))
    if "@@" in text:
        raise SystemExit(f"unfilled placeholder near: {text[text.index('@@') - 40:text.index('@@') + 40]!r}")
    return text


def harness(b: dict) -> dict:
    return {**HARNESS, **b.get("harness", {})}


def values(name: str, b: dict) -> dict:
    p, h = PARAMS, harness(b)
    sh = Shape(p["T"], p["D"], p["DP"], p["n"], p["w"])
    lg = lambda v: v.bit_length() - 1
    d = {"NAME": f"accel_core/{name}", "T": sh.T, "D": sh.D, "DP": sh.DP, "N": sh.n, "W": sh.w, "WACC": sh.w_acc,
         "DW": sh.n * sh.w, "YW": sh.n * sh.w_acc, "NXW": sh.nx // sh.n, "NWW": sh.nw // sh.n, "NYW": sh.ny // sh.n,
         "AX": lg(sh.nx // sh.n), "AW": lg(sh.nw // sh.n), "AY": lg(sh.ny // sh.n),
         "NCASES": h["cases"], "NSEEDS": h["seeds"], "NRUNS": h["cases"] * h["seeds"], "SEED": h["seed"],
         "D_BOUND": h["d_bound"], "OFF_CAP": h["off_cap"], "EXTRA_PORTS": b.get("extra_ports", ""),
         "SP_NOTE": b.get("sp_note", ""), "MAX_CYCLES": 0,           # no contract sets tb.sv's own limit on a run
         "ERR_CONN": ", .err(err)" if b.get("extra_ports") else "",
         "ERR_TIE": "" if b.get("extra_ports") else "  assign err = 1'b0;                              // no err port",
         "CREDIT": (b["contract"] or {}).get("credit_limit", 0), "WORST": int(b["cost"] == "worst"),
         "SP_BOUND": (b["contract"] or {}).get("starting_point_bound", ""), "CONTRACT": ""}
    d["COST"] = fill((SRC / "description" / f"cost_{b['cost']}.md").read_text(), d).rstrip("\n")
    if b["contract_text"]:
        d["CONTRACT"] = "\n" + fill((SRC / "description" / b["contract_text"]).read_text(), d)
    return d


def lean_source(name: str, override_dir: str | None = None) -> str:
    over = SRC / "lean" / (override_dir or "-") / name
    return (over if over.exists() else SRC / "lean" / name).read_text()


def merge_lean(parts: list, internal: set) -> tuple:
    """Merge src/lean files into one module: (imports, body). Imports of modules in `internal` (the ones merged here)
    are dropped, the others collected in order; each file's body goes into its own section, so its `open`s and
    `variable`s stay local to it."""
    imports, bodies = [], []
    for name, text in parts:
        lines, k, head = text.splitlines(), 0, []
        while k < len(lines) and (lines[k].startswith("import ") or lines[k].startswith("--") or not lines[k].strip()):
            if lines[k].startswith("import "):
                if lines[k].split()[1] not in internal and lines[k] not in imports:
                    imports.append(lines[k])
            elif lines[k].strip():
                head.append(lines[k])
            k += 1
        body = "\n".join(head + lines[k:]).strip("\n")
        bodies.append(f"section -- src/lean/{name}\n\n{body}\n\nend -- src/lean/{name}\n")
    return imports, "\n".join(bodies)


def spec_lean(lb: dict) -> str:
    """lean/slot/Spec.lean: the task and the contract merged from src/lean, closed by `Spec.Correct`."""
    imports, body = merge_lean([(f, lean_source(f, lb.get("override_dir"))) for f in lb["spec"]],
                               {f[:-5] for f in lb["spec"]})
    return (f"-- GENERATED by gen_benchmarks.py from src/lean/{' + '.join(lb['spec'])}; do not edit here.\n"
            f"-- The slot's spec. Every design of the slot proves\n--   theorem implements : {lb['statement']}\n"
            + "\n".join(imports) + "\n\n" + body
            + "\nnamespace Spec\nopen SpireSemantics Interface\n\n"
            "/-- What a design of this slot must satisfy (the statement every proof targets). -/\n"
            f"{lb['correct']}\n\nend Spec\n")


def implements_statement(b: dict, circuit: str) -> str:
    bound = (b["contract"] or {}).get("starting_point_bound", "")
    return b["lean"]["statement"].replace("<Circuit>", circuit).replace("<WORST_CYCLES>", str(bound))


def golden_proof_lean(b: dict) -> str:
    """lean/slot/GoldenCircuitProof.lean: the starting point's proof merged from src/lean, closed by `implements`,
    the theorem a slot checks once when it is set up."""
    lb = b["lean"]; proof = lb["starting_point_proof"]
    imports, body = merge_lean([(f, lean_source(f, lb.get("override_dir"))) for f in proof["parts"]],
                               {f[:-5] for f in proof["parts"]})
    return (f"-- GENERATED by gen_benchmarks.py from src/lean/{' + '.join(proof['parts'])}; do not edit here.\n"
            "-- The starting point's proof: GoldenCircuit (the starting point, translated) satisfies the slot's spec.\n"
            + "\n".join(imports) + "\n\n" + body
            + "\nnamespace GoldenCircuitProof\nopen SpireSemantics Interface\n\n"
            "/-- The statement the gate checks for the starting point when the slot is set up. -/\n"
            f"theorem implements : {implements_statement(b, 'GoldenCircuit')} :=\n  {proof['by']}\n\n"
            "end GoldenCircuitProof\n")


def metric_setting() -> dict:
    """The top-level entry of a metadata.json for RTLSCOUT_METRIC: nothing when it is off."""
    return {} if RTLSCOUT_METRIC is None else {"rtlscout_metric": dict(RTLSCOUT_METRIC)}


def metric_system() -> str:
    """The measurement system a slot's runs rank by: `transistors`, or the one RTLSCOUT_METRIC writes."""
    return "transistors" if RTLSCOUT_METRIC is None else rtlscout_system(RTLSCOUT_METRIC)


def sim_block(b: dict) -> dict:
    """metadata.json `sim`: what spire-hdl's simulation contract slot runs (set-verification --testbench --from):
    ENV_CHECKS for every contract (their longest runs count for the observed worst case), and C3's upsets with
    pysim.py (Spire's simulator, flips_per_run per fault-free run; pysim.py reads them from the metadata.json beside
    it); keep_registers as in the Lean block."""
    sim = {"objective": "warp" if b["cost"] == "worst" else "arp",
           "testbench_checks": [dict(c) for c in ENV_CHECKS]}
    if (b["contract"] or {}).get("flips_per_run"):
        sim["python_checks"] = [{"name": "upsets", "script": "pysim.py",
                                 "files": ["pysim.py", "env.py", "metadata.json"], "args": ["--quiet"]}]
    if b["lean"].get("keep_registers"):
        sim["keep_registers"] = True
    return sim


def generate(name: str, out: Path) -> None:
    b = BENCHMARKS[name]
    v = values(name, b)
    out.mkdir(parents=True)
    (out / "description.md").write_text(fill((SRC / "description" / "base.md").read_text(), v))
    meta = {"name": name, "module_name": "accel_core", "tb_module": "tb", "language": "spirehdl",
            "starting_point": "context/starting_point.py", "cost_metric": "area_runtime_product",
            "technology": "asap7", "target_delay": 500,
            "params": PARAMS, "harness": harness(b), "contract": b["contract"], **metric_setting(),
            "lean": {"dir": "lean/slot", "frozen": FROZEN, "objective": "warp" if b["cost"] == "worst" else "arp",
                     **b["lean"],
                     "starting_point_proof": {"circuit": "GoldenCircuit.lean", "file": "GoldenCircuitProof.lean",
                                              "theorem": "GoldenCircuitProof.implements : "
                                                         + implements_statement(b, "GoldenCircuit"),
                                              **b["lean"]["starting_point_proof"]}},
            "sim": sim_block(b),
            "source": {"origin": "own design: accel_core, one core of many (proposal Sec. 18)",
                       "generator": "metadocuments/accel_contracts/gen_benchmarks.py"}}
    (out / "metadata.json").write_text(json.dumps(meta, indent=2) + "\n")
    (out / "tb.sv").write_text(fill((SRC / "tb.sv.in").read_text(), v))
    sh = Shape(PARAMS["T"], PARAMS["D"], PARAMS["DP"], PARAMS["n"], PARAMS["w"])
    (out / "vectors.dat").write_text(vectors_dat(sh, HARNESS["cases"], HARNESS["seed"]))
    for f in ("env.py", "pysim.py"):
        (out / f).write_text((SRC / f).read_text())
    (out / "context").mkdir()
    shutil.copyfile(SRC / b["starting_point"], out / "context" / "starting_point.py")

    lean = out / "lean"; slot = lean / "slot"; slot.mkdir(parents=True)   # slot: the files of the slot's lean/
    lb = b["lean"]
    for f in ("lean-toolchain", "lake-manifest.json"):
        (lean / f).write_text(lean_source(f))
    (slot / "Spec.lean").write_text(spec_lean(lb))
    (slot / "GoldenCircuitProof.lean").write_text(golden_proof_lean(b))
    modules = [f[:-5] for f in [*FROZEN, "GoldenCircuit.lean", "GoldenCircuitProof.lean"]]
    (lean / "lakefile.lean").write_text("import Lake\nopen Lake DSL\n\npackage accel\n\n@[default_target]\n"
                                        "lean_lib Accel where\n  srcDir := \"slot\"\n"
                                        f"  roots := #[{', '.join('`' + m for m in modules)}]\n")
    (lean / "Audit.lean").write_text("import GoldenCircuitProof\n#print axioms GoldenCircuitProof.implements\n")
    shutil.copyfile(Path(bridge.__file__).parent / "SpireSemantics.lean", slot / "SpireSemantics.lean")
    sp = load_module(SRC / b["starting_point"], f"starting_point_{name}")
    net = sp.build(sp.AccelCfg(T=PARAMS["T"], D=PARAMS["D"], DP=PARAMS["DP"], n=PARAMS["n"], w=PARAMS["w"]))
    ports = bridge.netlist_ports(net)
    (slot / "Interface.lean").write_text(bridge.interface_to_lean(ports))
    opts = bridge.LeanExportOptions(namespace="GoldenCircuit", source_name="accel_core", ports=ports,
                                    state_addressing=lb.get("state_addressing", False))
    (slot / "GoldenCircuit.lean").write_text(bridge.netlist_to_lean(net, options=opts))


def compare(a: Path, b: Path) -> list:
    files = lambda root: {str(p.relative_to(root)) for p in root.rglob("*")
                          if p.is_file() and not {".lake", "__pycache__"} & set(p.parts)}
    fa, fb = files(a), files(b)
    diffs = [f"only in {a.name}: {f}" for f in sorted(fa - fb)] + [f"missing: {f}" for f in sorted(fb - fa)]
    diffs += [f"differs: {f}" for f in sorted(fa & fb) if not filecmp.cmp(a / f, b / f, shallow=False)]
    return diffs
