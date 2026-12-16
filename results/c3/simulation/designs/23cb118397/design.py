"""noc_router: stop-and-wait reads with forward priority (window 10), slotted writes.

As v7 (request address as an OR of one-hot gated sources), and the own write is gated with the slot alone: a flit that
arrives in the slot cycle is all-zero (it left the west end of the row as the constant 0 and was only forwarded
since: no tile is 4 links away), and what a router sends in a slot without an offered write is not valid and is never
merged with another flit.  The control registers hold complements.  See rt_gen.py and model_check.py.
"""
from rt_gen import build_variant

WORST_CYCLES = 10


def build():
    return build_variant(wmerge="orslot", qmerge="h2", stray=True, hop_or=True, enc="a", inv=(1, 0), cinv=(1, 1, 1),
                         pinv=(0, 1))
