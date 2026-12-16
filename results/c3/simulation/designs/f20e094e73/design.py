"""noc_router: stop-and-wait reads with forward priority (window 10), slotted writes; flits that are not valid are all-zero, so the merge on every link is an OR. See rt_gen.py."""
from rt_gen import build_variant
WORST_CYCLES = 10


def build():
    return build_variant(wmerge="or", qmerge="or")
