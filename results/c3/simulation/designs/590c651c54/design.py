"""noc_router: stop-and-wait reads with forward priority (window 10), slotted writes.

As v12 (other polarities of the phase registers, another grouping of the request address OR): the write payload (address and data to the east) is driven to all-ones while rst is high.  During reset
every register of the harness (links, ports, stages) is held in reset and takes nothing, so what the router drives
then is free; with the reset in the OR the last gate of every payload bit is an inverter.  See rt_gen.py and
model_check.py.
"""
from rt_gen import build_variant

WORST_CYCLES = 10


def build():
    return build_variant(wmerge="orph", qmerge="h4", stray=True, hop_or=True, enc="a", inv=(1, 0), cinv=(1, 0, 0),
                         pinv=(0, 0), dc=3, wrst=1)
