"""noc_router: stop-and-wait reads with forward priority (window 10), slotted writes.

As v7 (request address as an OR of one-hot gated sources, own write gated with slot and valid), with the in-flight
flag and the two-waiting flag held as complements.  See rt_gen.py and model_check.py.
"""
from rt_gen import build_variant

WORST_CYCLES = 10


def build():
    return build_variant(wmerge="or", qmerge="h4", stray=True, hop_or=True, enc="a", inv=(1, 0), cinv=(1, 0, 1),
                         pinv=(1, 1))
