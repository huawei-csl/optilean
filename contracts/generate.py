"""Regenerate the paper contracts or check them without touching the working tree."""
import argparse
import shutil
import tempfile
from pathlib import Path

import gen_benchmarks as cores
import gen_router as router
import gen_router_upset as upset

ROOT = Path(__file__).resolve().parent
# Keep historical identifiers inside the generated files for the frozen slots.
BUILDERS = {
    "c1_core": lambda out: cores.generate("c2_credit_bounded", out),
    "c2_core_upset": lambda out: cores.generate("c3_upset", out),
    "c3_router": router.generate,
    "c4_array_upset": upset.generate,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if generated files differ")
    args = parser.parse_args()
    stale = False
    with tempfile.TemporaryDirectory() as tmp:
        for name, build in BUILDERS.items():
            source, target = Path(tmp) / name, ROOT / name
            build(source)
            if args.check:
                differences = cores.compare(source, target)
                print(name, *differences or ["OK"], sep="\n  ")
                stale |= bool(differences)
            else:
                shutil.copytree(source, target, dirs_exist_ok=True)
                print(f"Wrote {name}")
    return int(stale)


if __name__ == "__main__":
    raise SystemExit(main())
