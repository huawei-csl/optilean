# `accel_core`: a matrix-multiply core, one of many

Sequential, task-level design task. You design the module `accel_core`; the testbench is a fixed harness that owns
the memories and models the shared memory system the core sits in. The core issues its own reads and writes and
decides how many cycles to take. Your job is to compute the result correctly in every environment the protocol allows
and to minimize the cost metric.

The core is meant to run as one of N identical cores. Each core sees its own address space; caches and the other
cores' traffic show up only as read latency and as write backpressure, which is how the harness models them.

## Task

Compute `Y = X · W` over the integers, exactly:

- `X` is `T × D` (activations), `W` is `D × D'` (weights), both signed two's complement, `w` bits per element.
- `Y` is `T × D'`, each element a signed `w_acc`-bit two's-complement integer, `w_acc = 2w + log2(D)`. This width is
  exact for signed operands, so no result overflows and none is truncated.
- This benchmark: `T = @@T@@`, `D = @@D@@`, `D' = @@DP@@`, `w = @@W@@`, `w_acc = @@WACC@@`, tile size `n = @@N@@`.

## Memory and words

The testbench owns three memories. A word is one *tile row*: `n` consecutive elements of one matrix row, element 0
in the low bits.

| Memory | Words | Word address of elements `[r][c .. c+n)` | Word width |
|---|---|---|---|
| X | `T·D/n` = @@NXW@@ | `r·(D/n) + c/n` | `n·w` = @@DW@@ |
| W | `D·D'/n` = @@NWW@@ | `r·(D'/n) + c/n` | `n·w` = @@DW@@ |
| Y | `T·D'/n` = @@NYW@@ | `r·(D'/n) + c/n` | `n·w_acc` = @@YW@@ |

## Ports

Module name `accel_core`. All signals are synchronous to `clk`; `rst` is asynchronous and active high (Spire's
framework reset: write the design with `with_clock=True, with_reset=True`). Data words are unsigned bit vectors
holding the packed elements.

| Port | Dir | Width | Meaning |
|---|---|---|---|
| `clk`, `rst` | in | 1 | clock, reset |
| `rda_req` | out | 1 | request one X word this cycle |
| `rda_addr` | out | @@AX@@ | its word address |
| `rda_valid` | in | 1 | an X response is present this cycle |
| `rda_data` | in | @@DW@@ | the response word, meaningful only while `rda_valid` is high |
| `rdw_req` | out | 1 | request one W word this cycle |
| `rdw_addr` | out | @@AW@@ | its word address |
| `rdw_valid` | in | 1 | a W response is present this cycle |
| `rdw_data` | in | @@DW@@ | the response word, meaningful only while `rdw_valid` is high |
| `wr_valid` | out | 1 | offer one Y word this cycle |
| `wr_addr` | out | @@AY@@ | its word address |
| `wr_data` | out | @@YW@@ | the word |
| `wr_ready` | in | 1 | the harness accepts writes this cycle |
| `done` | out | 1 | the result is complete |
@@EXTRA_PORTS@@
## Protocol

- **Reads.** A request is a cycle with `*_req` high; the harness accepts every request (there is no request
  backpressure) and any number may be outstanding. Responses on a channel come back **in request order**, one per
  cycle at most, at least one cycle after their request: the response to a request in cycle `t` is valid in some
  cycle `≥ t + 1`. The latency is not fixed (see Environment). While `*_valid` is low, `*_data` is garbage.
- **Writes.** A write is committed in a cycle in which `wr_valid` and `wr_ready` are both high; then `wr_data` is
  stored at `wr_addr` at the end of that cycle. Writes may come in any order; a later write to the same address
  overwrites an earlier one. A design may change or withdraw an offered write while `wr_ready` is low.
- **Done and observation.** The result is the Y memory at the **first cycle in which `done` is high**: every write
  committed in an earlier cycle counts, a write offered in that cycle does not. Nothing after that cycle is observed.
  `done` must rise for every input and every environment behaviour (the testbench has a watchdog).

A correct design must meet the task in **every** environment that obeys this protocol, not only in the one the
testbench samples.

## Environment

The testbench models the shared memory system with a seeded random process (identical in `tb.sv` and `pysim.py`):

- **Read latency** of each request: `1 + cache + contention`. Cache: a hit with probability 3/4 adds 0..2 cycles, a
  miss adds 4..13. Contention: requests of the other cores queued ahead, `Binomial(6, 1/2)` cycles (3 other cores, at
  most 2 requests each, each present with probability 1/2, one cycle of service each). So every latency is 1..20, and
  responses stay in request order (a response may be held back behind an earlier, slower one).
- **Write backpressure**: `wr_ready` is an on/off process, on → off with probability 1/8 per cycle, off → on with
  probability 1/4, and never off for more than 19 cycles in a row.
- Every response therefore arrives within 20 cycles of its request, and in every 20 consecutive cycles `wr_ready` is
  high at least once.

This random process is one environment among many. The design must work in all of them, and it is also checked in
others than this one. Examples of what the memory system may do instead, alone or mixed, changing at any time:

- **Slow at a fixed rate.** One response on a channel every 20 cycles, say, however many requests are outstanding.
  A response then waits for the whole queue ahead of it: with `k` requests outstanding, the last one arrives about
  `20·k` cycles after its request, not within 20.
- **Uneven.** One read channel answered in the next cycle and the other slowly, or reads fast and writes rarely
  accepted, with the roles swapped later.
- **Phases.** On each channel independently, a burst of responses in consecutive cycles, then a long gap, then a
  burst again, with phases of any length.
- **Timed against the design.** `wr_ready` low for a long stretch exactly while results wait to be written and
  responses keep arriving, or a late response exactly where the design depends on it.
- **As fast as possible.** Every response in the cycle after its request, every write accepted.

## Freedom

Everything not fixed above: access order, tiling and loop order, prefetching and the number of outstanding requests,
buffering, the number and kind of multipliers or PEs, pipelining, latency, and the form of the control (counters,
state machines, tables). Reading an address more than once is allowed.
@@CONTRACT@@
## Testbench and cost

@@COST@@

## Starting point

`starting_point.py` is a working, correct Spire design: one `n×n×n` tile engine (`n³ = 64` multipliers),
output-stationary, inner-product order, one outstanding request per read channel, the load, multiply and write
phases strictly one after another. It is one correct design, not a template. `python starting_point.py` writes
`design.v` with top module `accel_core`; `build()` returns the netlist.
@@SP_NOTE@@