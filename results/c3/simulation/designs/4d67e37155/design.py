"""noc_router: stop-and-wait reads with forward priority (window 10), slotted writes.

As v2 (invalid flits are all-zero, every merge is an OR), and: a response is forwarded with its valid bit unchanged
(a tile's own response leaves the 4-tile line untaken, its tag wraps to 3), and the older request slot holds the
complement of the address.  See rt_gen.py.
"""
from rt_gen import build_variant

WORST_CYCLES = 10


def build():
    return build_variant(wmerge="or", qmerge="or", stray=True, inv=(1, 0))
