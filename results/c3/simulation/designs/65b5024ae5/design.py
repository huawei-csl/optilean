"""noc_router: stop-and-wait reads with forward priority (window 10), slotted writes.

As v14 with another grouping of the request address OR: three more outputs are forced while rst is high (when every register of the harness is held in reset and
takes nothing): the write valid to 1, the low tag bit of a request to 0 and its high tag bit to 1.  With the reset in
it, the last gate of each is one the flow does not buffer.  See rt_gen.py and model_check.py.
"""
from rt_gen import build_variant

WORST_CYCLES = 10


def build():
    return build_variant(wmerge="orph", qmerge="h7", stray=True, hop_or=True, enc="a", inv=(1, 0), cinv=(1, 0, 0),
                         pinv=(0, 0), dc=3, wrst=1, orst=(1, 0, 2, 1, 0))
