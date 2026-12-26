"""Published OptiLean designs. Bypass the old to_netlist() CLI entry points."""
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[2]
PROOF = ROOT / "contracts/c3_router/lean"
Core = run_path(str(ROOT / "results/c1/lean/designs/63b6b55d79/design.py"))["AccelGolden"]
Router = run_path(str(ROOT / "contracts/src/router/router.py"))["RouterGolden"]
