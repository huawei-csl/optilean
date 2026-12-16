"""noc_router: stop-and-wait reads with forward priority (window 10), slotted writes.

As v3 (invalid flits all-zero and OR merges, responses forwarded with their valid bit unchanged), and: the hop tag of
a forwarded request or write is incremented without a carry XOR (a flit that arrives for forwarding on a 4-tile line
has a tag of at most 2), and the phase registers hold complements.  See rt_gen.py.
"""
from rt_gen import build_variant

WORST_CYCLES = 10


def build():
    return build_variant(wmerge="or", qmerge="or", stray=True, hop_or=True, enc="a", inv=(1, 0), cinv=(0, 0, 0),
                         pinv=(1, 1))
