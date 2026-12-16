"""Recheck archived admissions or measure the archived Verilog with ASAP7."""
import argparse
import json
import os
import shutil
import tempfile
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from .archive import ROOT, best, entries, read, runs
from .db import evaluate


def port_core_proof(path):
    """Lean 4.36 expands appended bit vectors before the address lemma matches."""
    text = path.read_text()
    for address, args in (("xa", "w.s.ti w.s.row w.s.tl"), ("wa", "w.s.tl w.s.row w.s.tj")):
        old = f"deliver, addr_toNat, {address}]"
        if text.count(old) != 1:
            raise ValueError(f"Unexpected address proof in {path.name}")
        text = text.replace(old, f"deliver, {address}]; simpa [BitVec.toNat_append] using addr_toNat {args}")
    path.write_text(text)


def same(label, actual, expected):
    if actual != expected:
        raise ValueError(f"{label} differs from the archive: {actual!r} vs {expected!r}")


def verify(run, key, work):
    """Reinsert into a private DB, omitting this candidate so Spire cannot deduplicate it."""
    from spire.design_db import insert_design, seed_original
    from spire.design_db.insert import staged_python_source

    spec = read(run / "run.json")["spec_key"]
    db = work / "db"
    slot = db / "v1" / spec
    shutil.copytree(run / "slot", slot, ignore=shutil.ignore_patterns("gate_log.jsonl"))
    designs = entries(run)
    (slot / "designs").mkdir()
    for previous, source in designs.items():
        if previous == key:
            break
        shutil.copytree(source, slot / "designs" / previous)

    design = designs[key]
    starting = key.startswith("original:")
    proof = None
    if run.name == "lean":
        policy = slot / "verification.json"
        settings = read(policy)
        settings.update(proof_check="strict", toolchain="leanprover/lean4:v4.36.0")
        policy.write_text(json.dumps(settings))
        if starting:
            proof = slot / "lean/GoldenCircuitProof.lean"
        else:
            proof = Path(shutil.copy(next((design / "lean").glob("*_Proof.lean")), work))
        if run.parent.name in ("c1", "c2"):
            port_core_proof(proof)

    if starting:
        result = seed_original(spec, db=db, recheck_proof=True, sandbox=False)
    else:
        # Offline replay of the bundled sources inside a disposable container.
        with staged_python_source(design, work) as staged:
            result = insert_design(spec, staged, db=db, source="agent:rtl-slot", proof=proof, sandbox=False)

    same("deduplicated", result.deduped, False)
    same("design ID", result.design_id, key)
    actual = slot / "designs" / key
    same("AAG", (actual / "design.aag").read_bytes() == (design / "design.aag").read_bytes(), True)
    before, after = [read(d / "provenance.json") for d in (design, actual)]
    same("structure", after["struct_hash"], before["struct_hash"])
    same("statement", after["verification"].get("statement"), before["verification"].get("statement"))
    if run.name == "lean":
        same("proof check", after["verification"]["proof_check"], "strict")
        if not starting:
            circuit = next((design / "lean").glob("*_Circuit.lean"))
            same("Lean circuit", (actual / "lean" / circuit.name).read_bytes() == circuit.read_bytes(), True)
    expected, measured = [read(d / "metrics.json") for d in (design, actual)]
    for field in ("testbench", "worst_cycles", "aig", "transistors"):
        same(field, measured.get(field), expected.get(field))
    return measured["asap7"]["metrics"]


def measure(run, design):
    from rtlscout.design_db_score import measure_design

    settings = read(run / "slot/verification.json")
    values, _ = measure_design(design / "design.v", **settings["rtlscout_metric"],
                               keep_registers=settings.get("keep_registers", False))
    return values


def replay(job):
    run, key, mode = job
    design = entries(run)[key]
    label = f"{run.parent.name}/{run.name}/{design.name}"
    previous = Path.cwd()
    try:
        with tempfile.TemporaryDirectory() as tmp:
            os.chdir(tmp)
            try:
                if mode == "evaluate":
                    evaluate(run, key)
                    return True
                values = measure(run, design) if mode == "measure" else verify(run, key, Path(tmp))
            finally:
                os.chdir(previous)
        expected = read(design / "metrics.json")["asap7"]["metrics"]
        for field in ("area", "delay", "adp"):
            same(field, values[field], expected[field])
    except Exception as exc:
        print(f"FAIL {label}: {exc}", flush=True)
        return False
    print(f"PASS {label}   {values['area']:.3f} µm²   {values['delay']:.3f} ps", flush=True)
    return True


def isolated(job):
    # Each synthesis must start with a fresh process. The EDA tools launch child processes too.
    run, key, mode = job
    command = [sys.executable, "-m", "experiments.replay", mode,
               "--contract", run.parent.name, "--gate", run.name, "--design", entries(run)[key].name]
    return subprocess.run(command).returncode == 0


def verify_contract(folder):
    """Check the current starting design and its proof against a fresh Spire translation."""
    with tempfile.TemporaryDirectory() as tmp:
        result = subprocess.check_output(["spire", "db", "set-verification", "--lean", "--from", folder,
                                          "--check", "--budget", "1200", "--db", tmp])
        if json.loads(result)["proof_check"] != "strict":
            raise ValueError(f"{folder.name} requires strict proof checking")
    print(f"PASS {folder.name} starting design", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["verify", "measure", "evaluate"])
    parser.add_argument("--contract", choices=["c1", "c2", "c3", "c4"])
    parser.add_argument("--gate", choices=["lean", "simulation"])
    parser.add_argument("--design", default="best", help="best, starting, all or a ten-character ID")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.mode == "verify" and args.design in ("starting", "all") and args.gate != "simulation":
        names = [args.contract] if args.contract else ["c1", "c2", "c3", "c4"]
        contracts = [next((ROOT / "contracts").glob(f"{name}_*")) for name in names]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(verify_contract, contracts))
        if args.contract == "c4":
            return 0  # C4 has a contract but no archived optimization run.
    jobs = []
    for run in runs():
        if args.contract and args.contract != run.parent.name or args.gate and args.gate != run.name:
            continue
        records = entries(run)
        target = {"starting": next(iter(records.values())).name, "best": best(run).name}.get(args.design, args.design)
        for key, design in records.items():
            if target in ("all", design.name):
                jobs.append((run, key, args.mode))
    if not jobs:
        parser.error("no matching design")
    if len(jobs) == 1:
        return 0 if replay(jobs[0]) else 1
    # Schedule the longest testbenches first.
    jobs.sort(key=lambda job: (job[0].parent.name != "c2", job[0].name != "simulation"))
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        passed = sum(pool.map(isolated, jobs))
    print(f"{passed}/{len(jobs)} passed")
    return 0 if passed == len(jobs) else 1


if __name__ == "__main__":
    raise SystemExit(main())
