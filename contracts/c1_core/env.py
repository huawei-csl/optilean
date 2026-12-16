"""Environment model and test cases of the accel_core benchmarks, shared by gen_benchmarks.py and pysim.py.

The core is one of N identical cores behind a shared memory system with caches: from its point of view, cache misses
and the other cores' traffic show up as read latency, and the shared write path as wr_ready low (proposal Sec. 18).
tb.sv implements the same model; both draw from one xorshift32 stream in the same order, so a Python run and a
Verilator run of the same seed see the same latencies, the same wr_ready pattern and the same garbage data.

Per clock edge (end of cycle t), in this order:
  1. if rda_req: u = rnd(), v = rnd(); latency L = 1 + cache(u) + contention(v); arrival = max(t + L, last_A + 1)
  2. if rdw_req: the same for W
  3. wr_ready for cycle t+1: u = rnd(); on -> off if u % 8 == 0; off -> on if u % 4 == 0 or the off-run is OFF_CAP
  4. garbage read data for cycle t+1 (driven while valid is low): words_per(n*w) rnd() calls for A, then for W
In the deterministic environment the draws are made but ignored: L = 1 and wr_ready = 1. In the adversarial one too:
L = D_BOUND, and wr_ready is decided at the start of each cycle from the design's offer (evaluated with wr_ready low):
low while a write is offered, until the off-run reaches OFF_CAP; high otherwise, which spends the window while the
design cannot use it. Every read and every write then waits as long as BoundedFair D_BOUND allows: the witness for
the bounded-response contract.

Two further environments apply the rely itself instead of a latency per request (tb.sv ENV = 3, 4). BoundedFair D_BOUND
promises each read channel one response in every D_BOUND consecutive cycles, so requests that are outstanding together
may be answered D_BOUND cycles apart; the environments above answer them in consecutive cycles. Here the environment
decides in every cycle, per read channel, whether it serves the channel (answers its oldest outstanding request, which
was issued in an earlier cycle); steps 1 and 2 above only make their draws:
  slowest  a channel with an outstanding request is served only when it was not served in the OFF_CAP cycles before;
           a cycle without an outstanding request counts as served. wr_ready as in the adversarial environment.
  phases   every channel (X reads, W reads, writes) alternates between a fast phase (served in every cycle; wr_ready
           high) and a slow phase (as in `slowest`). A phase lasts 1 + r % (4 << k) cycles, r random; the exponent k
           in 0..7 is drawn per run, channel and kind of phase, so a run mixes bursts, stalls and long phases at
           different time scales. The phases come from a second xorshift32 stream (class Phases), so the draws above
           are the same in every environment.
Both are defined from the rely and the ports alone, without knowledge of a design.

cache(u): a hit with probability 3/4 (u % 4 < 3), 0..2 extra cycles ((u >> 8) % 3); a miss, 4..13 ((u >> 8) % 10).
contention(v): requests of the other N - 1 = 3 cores ahead in the shared queue, at most C = 2 each, each present with
probability 1/2 and served in t_service = 1 cycle: Binomial(6, 1/2) = popcount(v & 63).
In the first three environments every latency is in 1..D_BOUND and responses are in order, so every response arrives
within D_BOUND cycles of its request; in `slowest` and `phases` a request can wait longer, behind the requests ahead of
it. In all of them a read channel with an outstanding request is never left without a response for more than OFF_CAP =
D_BOUND - 1 cycles in a row, and wr_ready is never low for more than OFF_CAP cycles in a row. So every window of
D_BOUND consecutive cycles contains a response on each channel with an outstanding request and a cycle with wr_ready
high: the environment satisfies BoundedFair D_BOUND (AccelBounded in lean/slot/Spec.lean), the assumption of the
bounded-response contract. Both harnesses check this on every run: the longest such gap on a read channel, the
off-run bound, and in the first three environments the latency.
PLACEHOLDER distribution: to be replaced by parameters from a published DRAM and interconnect model.
"""
from __future__ import annotations

import random
from dataclasses import dataclass
from typing import List, Tuple

MASK32 = 0xFFFFFFFF
D_BOUND = 20          # every response within D_BOUND cycles of its request
OFF_CAP = D_BOUND - 1 # wr_ready low for at most OFF_CAP consecutive cycles, so high once in every D_BOUND


@dataclass(frozen=True)
class Shape:
    T: int
    D: int
    DP: int
    n: int
    w: int

    @property
    def w_acc(self) -> int:
        return 2 * self.w + (self.D.bit_length() - 1)

    @property
    def nx(self) -> int: return self.T * self.D        # X elements
    @property
    def nw(self) -> int: return self.D * self.DP       # W elements
    @property
    def ny(self) -> int: return self.T * self.DP       # Y elements


class XorShift32:
    def __init__(self, seed: int):
        self.x = (seed & MASK32) or 0x9E3779B9

    def __call__(self) -> int:
        x = self.x
        x ^= (x << 13) & MASK32
        x ^= x >> 17
        x ^= (x << 5) & MASK32
        self.x = x & MASK32
        return self.x


def words_per(bits: int) -> int:
    return (bits + 31) // 32


def garbage(rnd: XorShift32, bits: int) -> int:
    v = 0
    for k in range(words_per(bits)):
        v |= rnd() << (32 * k)
    return v & ((1 << bits) - 1)


def cache_latency(u: int) -> int:
    return (u >> 8) % 3 if u % 4 < 3 else 4 + (u >> 8) % 10


def contention_latency(v: int) -> int:
    return bin(v & 63).count("1")


ENVS = ("det", "contention", "adversary", "slowest", "phases")   # tb.sv ENV = 0 .. 4
DECIDED = ENVS[2:]   # wr_ready is decided at the start of the cycle
WINDOWED = ENVS[3:]  # the environment decides per cycle whether it serves a read channel; no latency per request
PHASE_SALT = 0x5851F42D


def read_latency(rnd: XorShift32, env: str) -> int:
    """Draw one request's latency (two draws, in every environment; not used in the windowed ones)."""
    u, v = rnd(), rnd()
    return {"contention": 1 + cache_latency(u) + contention_latency(v), "adversary": D_BOUND}.get(env, 1)


class Phases:
    """The `phases` environment: per channel (0: X reads, 1: W reads, 2: writes) a fast or a slow phase and the
    cycles left in it, from a second stream seeded with the run's seed."""

    def __init__(self, seed: int):
        self.rnd = XorShift32(seed ^ PHASE_SALT)
        self.fast, self.left, self.k = [], [0, 0, 0], []
        for _ in range(3):
            u = self.rnd()
            self.fast.append(u & 1); self.k.append(((u >> 4) % 8, (u >> 8) % 8))   # exponents: slow, fast phases

    def tick(self) -> list:
        """At the start of a cycle: which channels are in a fast phase in this cycle."""
        for ch in range(3):
            if self.left[ch] == 0:
                u = self.rnd()
                self.fast[ch] ^= 1
                self.left[ch] = 1 + (u >> 8) % (4 << self.k[ch][self.fast[ch]])
            self.left[ch] -= 1
        return self.fast


def next_ready(ready: int, off_run: int, u: int, env: str = "contention") -> Tuple[int, int]:
    """wr_ready and the length of the current off-run for the next cycle (the adversary decides at cycle start)."""
    if env == "det":
        return 1, 0
    if env in DECIDED:
        return ready, off_run
    if ready:
        return (0, 1) if u % 8 == 0 else (1, 0)
    if u % 4 == 0 or off_run >= OFF_CAP:
        return 1, 0
    return 0, off_run + 1


def adversary_ready(off_run: int, wr_valid: int) -> Tuple[int, int]:
    """The adversary's wr_ready for this cycle, given the off-run so far and the write the design offers."""
    return (0, off_run + 1) if wr_valid and off_run < OFF_CAP else (1, 0)


def run_seed(seed: int, case: int, k: int) -> int:
    """Seed of the stream for test case `case` under environment seed index `k`."""
    return (seed + 7919 * case + 104729 * k) & MASK32


# ---------------- test cases ----------------

def to_bits(v: int, width: int) -> int:
    return v & ((1 << width) - 1)


def matmul(sh: Shape, X: List[int], W: List[int]) -> List[int]:
    return [sum(X[i * sh.D + l] * W[l * sh.DP + j] for l in range(sh.D)) for i in range(sh.T) for j in range(sh.DP)]


def make_cases(sh: Shape, ncases: int, seed: int = 1) -> List[tuple]:
    """Corner cases first (zeros, all-min squared: the largest positive sum, min times max: the most negative,
    W = identity block pattern, random), then random cases."""
    lo, hi = -(1 << (sh.w - 1)), (1 << (sh.w - 1)) - 1
    rng = random.Random(seed)
    rand = lambda k: [rng.randint(lo, hi) for _ in range(k)]
    fixed = [([0] * sh.nx, [0] * sh.nw), ([lo] * sh.nx, [lo] * sh.nw), ([lo] * sh.nx, [hi] * sh.nw),
             (rand(sh.nx), [1 if (l % sh.DP) == j else 0 for l in range(sh.D) for j in range(sh.DP)])]
    cases = fixed[:ncases]
    while len(cases) < ncases:
        cases.append((rand(sh.nx), rand(sh.nw)))
    return [(X, W, matmul(sh, X, W)) for X, W in cases]


def row_word(elems: List[int], width: int) -> int:
    """Pack a tile row, element 0 in the low bits."""
    v = 0
    for k, e in enumerate(elems):
        v |= to_bits(e, width) << (width * k)
    return v


def x_word(sh: Shape, X: List[int], addr: int) -> int:
    row, chunk = divmod(addr, sh.D // sh.n)
    return row_word(X[row * sh.D + chunk * sh.n: row * sh.D + (chunk + 1) * sh.n], sh.w)


def w_word(sh: Shape, W: List[int], addr: int) -> int:
    row, chunk = divmod(addr, sh.DP // sh.n)
    return row_word(W[row * sh.DP + chunk * sh.n: row * sh.DP + (chunk + 1) * sh.n], sh.w)


def y_elems(sh: Shape, word: int) -> List[int]:
    m = (1 << sh.w_acc) - 1
    return [(word >> (sh.w_acc * k)) & m for k in range(sh.n)]


def vectors_dat(sh: Shape, ncases: int, seed: int = 1) -> str:
    """vectors.dat for tb.sv: per case X (T·D), W (D·D'), then golden Y (T·D'), row-major, one hex token per line,
    each element as a w_acc-bit two's-complement pattern (X and W use the low w bits)."""
    digits = (sh.w_acc + 3) // 4
    lines = [f"// accel_core vectors: T={sh.T} D={sh.D} D'={sh.DP} n={sh.n} w={sh.w} w_acc={sh.w_acc} "
             f"cases={ncases} seed={seed}",
             f"// per case: X[{sh.nx}] W[{sh.nw}] Y[{sh.ny}], row-major, {sh.w_acc}-bit two's complement"]
    for X, W, Y in make_cases(sh, ncases, seed):
        lines += [f"{to_bits(v, sh.w_acc):0{digits}x}" for v in (*X, *W, *Y)]
    return "\n".join(lines) + "\n"
