"""noc_router: stop-and-wait reads with forward priority (window 10), slotted writes.

As v10, and the tag of a forwarded write comes from the phase of the slot counter instead of an increment: a write is
sent with tag 0 in the slot and forwarded once per cycle, so in phase j it leaves with tag j.  See rt_gen.py and
model_check.py.
"""
from rt_gen import build_variant

WORST_CYCLES = 10


def build():
    return build_variant(wmerge="orph", qmerge="h3", stray=True, hop_or=True, enc="a", inv=(1, 0), cinv=(1, 0, 0),
                         pinv=(0, 1), dc=3)
