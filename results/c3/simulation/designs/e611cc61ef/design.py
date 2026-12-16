"""noc_router: stop-and-wait reads with forward priority (window 10), slotted writes with a different slot counter.

As v14, but the period-4 phase is a ring of three registers (slot -> a -> b -> none -> slot) with the slot in a
register of its own, instead of a 2-bit Johnson counter with a decoded slot; the write tag comes from the ring.
See rt_gen.py and model_check.py.
"""
from rt_gen import build_variant

WORST_CYCLES = 10


def build():
    return build_variant(phase="ring3", wmerge="orph", qmerge="h4", stray=True, hop_or=True, enc="a", inv=(1, 0),
                         cinv=(1, 0, 0), dc=3, wrst=1, orst=(1, 0, 2, 1, 0))
