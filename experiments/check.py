"""Check the contents of the portable archive without building any hardware."""
import hashlib
import json
from collections import Counter

from .archive import RESULTS, ROOT, entries, read, runs


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_run(run):
    slot = run / "slot"
    info = read(run / "run.json")
    policy = read(slot / "verification.json")
    source = policy["source"]
    contract = ROOT / source["folder"]
    check(info["method"] == policy["method"], run)
    check(digest(contract / "metadata.json") == source["metadata_sha"], contract)
    for name, sha in source["files_sha"].items():
        check(digest(slot / name) == sha, slot / name)
    if run.name == "lean":
        for field, module in [("spec", "Spec"), ("semantics", "SpireSemantics"),
                              ("interface", "Interface"), ("structured", "Structured"),
                              ("golden_proof", "GoldenCircuitProof")]:
            path = slot / "lean" / (module + ".lean")
            check(digest(path) == policy[field + "_sha"], path)
        check(digest(contract / "lean/slot/Spec.lean") == policy["spec_sha"], contract)

    history = [json.loads(line) for line in (slot / "gate_log.jsonl").read_text().splitlines()]
    check(all(row["verdict"] == "PASS" and row["kind"] == "insert" for row in history), run)
    designs = entries(run)
    verilog = read(RESULTS / "verilog_sha256.json")[f"{run.parent.name}/{run.name}"]
    check(set(verilog) == {d.name for d in designs.values()}, f"{run}: Verilog manifest differs from archive")
    required = {item["name"] for item in policy["testbench_checks"] + policy.get("python_checks", [])}
    check(required, f"{slot}: no checks in verification policy")
    checks = read(run / "adversarial.json")
    check(len(designs) == len(info["admitted"]) + 1, run)
    check(set(checks) == {k.split(":")[-1] for k in info["admitted"]}, run)
    hashes = Counter()
    for key, design in designs.items():
        provenance = read(design / "provenance.json")
        verification = provenance["verification"]
        metrics = read(design / "metrics.json")
        check(verification["method"] == policy["method"] and verification["verdict"] == "PASS", design)
        check(digest(design / "design.v") == verilog[design.name], f"{design}/design.v: SHA-256 mismatch")
        structure = hashlib.sha256((design / "design.aag").read_bytes().rstrip(b"\n")).hexdigest()
        check(provenance["struct_hash"] == structure, design)
        hashes[structure] += 1
        identity = structure
        if run.name == "lean":
            claim = json.dumps(verification["declared"], sort_keys=True)
            identity = hashlib.sha256((structure + "\n" + claim).encode()).hexdigest()
            check(verification["declared"]["WORST_CYCLES"] == metrics["worst_cycles"]["value"], design)
        check(identity == provenance.get("design_key", structure) and design.name == identity[:10], design)
        actual = metrics["testbench"]["checks"]
        check(set(actual) == required,
              f"{design}: expected checks {sorted(required)}, found {sorted(actual)}")
        for name, result in actual.items():
            check(result.get("pass") is True, f"{design}: {name} did not pass")
        if not key.startswith("original:"):
            record = checks[design.name]
            check((record["recorded"], record["kind"]) ==
                  (metrics["worst_cycles"]["value"], metrics["worst_cycles"]["kind"]), design)
    check(hashes == Counter(row["struct_hash"] for row in history), run)
    print(f"{run.relative_to(ROOT)}   {len(designs) - 1} admissions and one starting entry")


if __name__ == "__main__":
    for folder in runs():
        check_run(folder)
