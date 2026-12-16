"""Read the portable Table IV records. Each run has its own frozen slot."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"


def read(path):
    return json.loads(path.read_text())


def runs():
    for contract in ("c1", "c2", "c3"):
        for gate in ("simulation", "lean"):
            yield RESULTS / contract / gate


def entries(run):
    """Map full Spire identifiers to portable directory names in admission order."""
    admitted = read(run / "run.json")["admitted"]
    designs = run / "designs"
    candidates = {key: designs / key.split(":")[-1] for key in admitted}
    starting, = set(designs.iterdir()) - set(candidates.values())
    return {"original:" + starting.name: starting, **candidates}


def score(metrics):
    from spire.design_db.select import metric_value

    objective = "swacp" if "objective_constants" in metrics else "warp"
    return metric_value(metrics, objective, "asap7")


def best(run):
    # The paper orders IDs before taking the minimum, including the tied C3 routers.
    candidates = [d for key, d in entries(run).items() if not key.startswith("original:")]
    return min(sorted(candidates), key=lambda d: score(read(d / "metrics.json")))
