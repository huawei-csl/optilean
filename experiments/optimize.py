"""Freeze a new contract and optionally launch RTLScout from the Docker host."""
import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from .archive import ROOT, read

RTL = ROOT / "deps/rtlscout"
SPIRE = RTL / "deps/spire-hdl/src"


def checked_image(image):
    """Check the local image once and use its immutable ID for all four roles."""
    image_id = subprocess.check_output(
        ["docker", "image", "inspect", "--format", "{{.Id}}", image], text=True,
    ).strip()
    subprocess.run([
        "docker", "run", "--rm", "--pull=never", "--network", "none", "--read-only",
        "--user", f"{os.getuid()}:{os.getgid()}",
        "-v", f"{ROOT}/experiments/check_image.py:/check_image.py:ro",
        "-v", f"{RTL}/rtlscout:/checkout/rtlscout:ro",
        "-v", f"{SPIRE}/spire:/checkout/spire:ro",
        image_id, "python", "-IB", "/check_image.py",
    ], check=True)
    return image_id


def freeze(contract, gate, db, image):
    """Populate a new DB inside the image with no provider access."""
    folder, = (ROOT / "contracts").glob(contract + "_*")
    db.mkdir()
    options = ["--lean", "--budget", "1200"] if gate == "lean" else ["--testbench"]
    subprocess.run([
        "docker", "run", "--rm", "--pull=never", "--network", "none", "--read-only",
        "--tmpfs", "/tmp:rw,exec,mode=1777", "--user", f"{os.getuid()}:{os.getgid()}",
        "-e", "HOME=/tmp", "-e", "LEAN_NUM_THREADS=4", "-e", "PYTHONDONTWRITEBYTECODE=1",
        "-v", f"{folder}:/contract:ro", "-v", f"{db}:/db", "-w", "/tmp", image,
        "spire", "db", "set-verification", "--db", "/db", *options, "--from", "/contract",
        "--author", "human",
    ], check=True)
    slot, = (db / "v1").glob("*/verification.json")
    policy = read(slot)
    if gate == "lean" and policy.get("proof_check") != "strict":
        raise ValueError("The trusted Lean slot must use strict proof checking")
    if not list((slot.parent / "designs").glob("original:*")):
        raise ValueError("Starting design was not seeded")
    return slot.parent.name


def launch(args, root, key):
    env = os.environ.copy()
    env.pop("ELAN_HOME", None)
    env.pop("RTLSCOUT_OPENCODE_HOME", None)
    env.update(RTLSCOUT_AGENT_IMAGE=args.image, RTLSCOUT_HOME=str(RTL),
               PYTHONPATH=os.pathsep.join([str(RTL), str(SPIRE)]))
    subprocess.run([
        sys.executable, "-m", "rtlscout.containers", "fill-slot",
        "--slot", key, "--db", root / "db", "--work-root", root / "work",
        "--model", args.model, "--agent-backend", "opencode", "--flow", "direct",
        "--mode", "orchestrated", "--wall-clock-min", str(args.minutes),
        "--agent-cpus", "8", "--agent-memory", "16g", "--agent-proof-check", "basic",
    ], cwd=RTL, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--contract", choices=["c1", "c2", "c3"], default="c1")
    parser.add_argument("--gate", choices=["lean", "simulation"], default="lean")
    parser.add_argument("--minutes", type=int, default=10)
    parser.add_argument("--image", default=os.getenv("RTLSCOUT_AGENT_IMAGE", "rtlscout:optilean"))
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--freeze-only", action="store_true", help="offline, without a model")
    action.add_argument("--model", help="provider:model for a live agent run")
    args = parser.parse_args()
    if args.minutes < 1 or (args.model is not None and ":" not in args.model):
        parser.error("specify a positive time budget and a provider:model for live runs")
    if args.model and not (SPIRE / "spire").is_dir():
        parser.error("initialize the nested RTLScout and Spire submodules first")
    if args.model:
        args.image = checked_image(args.image)
    runs = ROOT / "build/runs"
    runs.mkdir(parents=True, exist_ok=True)
    root = Path(tempfile.mkdtemp(prefix=f"{args.contract}-{args.gate}-", dir=runs))
    print(f"Run directory: {root}", flush=True)
    key = freeze(args.contract, args.gate, root / "db", args.image)
    print(f"Frozen {args.gate} slot {key}", flush=True)
    if args.model:
        launch(args, root, key)


if __name__ == "__main__":
    main()
