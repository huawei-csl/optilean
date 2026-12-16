"""noc_router: stop-and-wait reads with forward priority (window 10), slotted writes; the two waiting requests are kept
oldest-first (the oldest always in the same register, as in the starting point).  See rt_gen.py."""
from rt_gen import build_variant

WORST_CYCLES = 10


def build():
    return build_variant(wmerge="or", qmerge="or", stray=True, hop_or=True, fifo="old0", pinv=(1, 1))
