"""Compare the installed Python sources with the host checkouts inside Docker."""
from importlib.util import find_spec
from pathlib import Path


def sources(root):
    return {p.relative_to(root): p.read_bytes() for p in root.rglob("*.py")}


for package in ("rtlscout", "spire"):
    installed = sources(Path(find_spec(package).origin).parent)
    local = sources(Path("/checkout") / package)
    for path in sorted(installed.keys() | local.keys()):
        if installed.get(path) != local.get(path):
            raise SystemExit(f"Image differs from checkout at {package}/{path}. Run make image.")
