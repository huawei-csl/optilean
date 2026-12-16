"""noc_router: stop-and-wait reads with forward priority (window 10); writes without a common phase: a router sends
its own write when the row link is idle and its last write is at least 4 cycles old.  See rt_gen.py."""
from rt_gen import build_variant

WORST_CYCLES = 10


def build():
    return build_variant(wmerge="cool", qmerge="or", stray=True, hop_or=True, enc="a", inv=(1, 0), cinv=(0, 0, 0))
