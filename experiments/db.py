"""Restore the paper's Spire databases and evaluate admitted sources with the Spire CLI."""
import json
import shutil
import subprocess
import tempfile

from .archive import ROOT, entries, read, runs

DB = ROOT / "build/db"


def restore(gate):
    from spire.design_db import DesignDB

    # Each gate uses the same three spec keys with different verification policies.
    target = DB / gate
    if target.exists():
        if not (target / "v1/manifest.json").is_file():
            raise ValueError(f"Expected a Spire database in {target}")
        print(f"Reusing {target.relative_to(ROOT)}")
        return
    with tempfile.TemporaryDirectory(dir=DB) as tmp:
        db = DesignDB.open(tmp)
        for run in runs():
            if run.name != gate:
                continue
            spec = read(run / "run.json")["spec_key"]
            slot = db.slot_dir(spec)
            shutil.copytree(run / "slot", slot)
            records = entries(run)
            for key, design in records.items():
                shutil.copytree(design, slot / "designs" / key)
            name = run.parent.name
            db.update_manifest(name, {"spec_key": spec, "class": read(slot / "spec.json")["class"]})
            print(f"{gate}/{name}: {len(db.read_index(spec))} designs")
        db.root.rename(target)


def evaluate(run, key):
    """Use the restored slot's original policy. The database is mounted read-only."""
    db = DB / run.name
    name = run.parent.name
    spec = read(run / "run.json")["spec_key"]
    if read(db / "v1/manifest.json")["slots"][name]["spec_key"] != spec:
        raise ValueError(f"{name} in {db} differs from the archived contract")
    args = ["--design", key, "--slot", name, "--db", str(db)]
    subprocess.run(["spire", "db", "verify", *args], check=True, stdout=subprocess.DEVNULL)
    cost = json.loads(subprocess.check_output(["spire", "db", "cost", *args]))
    objective = cost["objective"]
    print(f"PASS {name}/{run.name}/{key.split(':')[-1]}   {cost['area']:.3f} µm²   "
          f"{cost['delay']:.3f} ps   {cost['cycles']} cycles   {objective}={cost[objective]:.3f}")


if __name__ == "__main__":
    for gate in ("simulation", "lean"):
        restore(gate)
