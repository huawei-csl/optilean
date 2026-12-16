"""noc_router: stop-and-wait reads with forward priority (window 10), slotted writes.

As v8, with two simplifications that hold in every reachable state (model_check.py lists the states of a tile: two
requests wait only while none is in flight): the older of two waiting requests is sent as soon as no flit arrives for
forwarding, and a second request comes to wait exactly when a flit arrives for forwarding.  See rt_gen.py.
"""
from rt_gen import build_variant

WORST_CYCLES = 10


def build():
    return build_variant(wmerge="orslot", qmerge="h2", stray=True, hop_or=True, enc="a", inv=(1, 0), cinv=(1, 0, 0),
                         pinv=(0, 1), dc=3)
