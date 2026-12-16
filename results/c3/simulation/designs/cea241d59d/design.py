"""noc_router: stop-and-wait reads with forward priority (window 10), slotted writes.

As v4, with the request address written as an OR of one-hot gated sources (older slot, latest slot, the core's
address, the forwarded flit) and the two-waiting flag held as its complement.  See rt_gen.py and model_check.py.
"""
from rt_gen import build_variant

WORST_CYCLES = 10


def build():
    return build_variant(wmerge="or", qmerge="h4", stray=True, hop_or=True, enc="a", inv=(1, 0), cinv=(0, 0, 1),
                         pinv=(1, 1))
