"""noc_router: stop-and-wait reads with forward priority (window 10), slotted writes. See rt_gen.py."""
from rt_gen import build_variant

WORST_CYCLES = 10


def build():
    return build_variant(phase="johnson", wmerge="mux", qmerge="mux")
