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
- This benchmark: `T = 8`, `D = 8`, `D' = 8`, `w = 4`, `w_acc = 11`, tile size `n = 4`.

## Memory and words

The testbench owns three memories. A word is one *tile row*: `n` consecutive elements of one matrix row, element 0
in the low bits.

| Memory | Words | Word address of elements `[r][c .. c+n)` | Word width |
|---|---|---|---|
| X | `T·D/n` = 16 | `r·(D/n) + c/n` | `n·w` = 16 |
| W | `D·D'/n` = 16 | `r·(D'/n) + c/n` | `n·w` = 16 |
| Y | `T·D'/n` = 16 | `r·(D'/n) + c/n` | `n·w_acc` = 44 |

## Ports

Module name `accel_core`. All signals are synchronous to `clk`; `rst` is asynchronous and active high (Spire's
framework reset: write the design with `with_clock=True, with_reset=True`). Data words are unsigned bit vectors
holding the packed elements.

| Port | Dir | Width | Meaning |
|---|---|---|---|
| `clk`, `rst` | in | 1 | clock, reset |
| `rda_req` | out | 1 | request one X word this cycle |
| `rda_addr` | out | 4 | its word address |
| `rda_valid` | in | 1 | an X response is present this cycle |
| `rda_data` | in | 16 | the response word, meaningful only while `rda_valid` is high |
| `rdw_req` | out | 1 | request one W word this cycle |
| `rdw_addr` | out | 4 | its word address |
| `rdw_valid` | in | 1 | a W response is present this cycle |
| `rdw_data` | in | 16 | the response word, meaningful only while `rdw_valid` is high |
| `wr_valid` | out | 1 | offer one Y word this cycle |
| `wr_addr` | out | 4 | its word address |
| `wr_data` | out | 44 | the word |
| `wr_ready` | in | 1 | the harness accepts writes this cycle |
| `done` | out | 1 | the result is complete |
| `err` | out | 1 | the core detected a fault and gives up (see the contract) |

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


## Contract: the credit limit and a bounded run time, also under a single register upset

A particle strike or a supply glitch can invert one flip-flop of the core. In a system of N cores, a core that then
reports a wrong result as finished corrupts the whole computation, and a core that hangs or floods the shared memory
system blocks it; a core that stops in time and says so can be restarted. The core therefore has the extra output
`err`: the core detected a fault and gives up. A run ends at the **first cycle in which `done` or `err` is high**; if
both are high in that cycle, it ended with `err`.

The shared memory system guarantees each core bounded service (**BoundedFair 20**): in every 20
consecutive cycles, each read channel with an outstanding request gets a response, and `wr_ready` is high at least
once. The testbench's environment (above) always satisfies this. The guarantee is per channel, not per request: one
response in every window, however many requests are outstanding. Every example under Environment satisfies it as long
as no gap is longer than this.

- **At most 2 outstanding requests per read channel.** A request is outstanding from the cycle after it is
  issued until the cycle its response is valid. At the end of every cycle, after that cycle's response (if any) has
  been delivered and its request (if any) has been issued, at most 2 requests per read channel may be
  outstanding. The limit holds in every environment the protocol allows, and after an upset until the run ends.
- **`done` means a correct result.** Whenever a run ends with `done`, `Y = X · W`, with or without an upset.
- **Without an upset: `done` within the bound, no false alarm.** Under BoundedFair 20 the run ends with
  `done` and `err` stays low. In a slower environment the core may give up with `err` instead of finishing.
- **With an upset: the run ends within the same bound, with `err` or with a correct `done`.** Invert any single
  register bit of the design in any cycle before the run has ended: the run must end with `err`, or with `done` and
  `Y = X · W`, and under BoundedFair 20 it must end within the bound. The bound is counted from reset
  release, not from the flip: the system restarts a core that reports `err`, and its schedule gives every core one
  bound for its first attempt. `err` is not required when the flip does no harm. Every register counts, including the
  ones that implement the detection.
- **The bound** is the core's worst case: the largest number of cycles until the run ends that an environment
  satisfying BoundedFair 20, an input and at most one upset can force. Often the slowest environment is the
  one in which every response and every write acceptance comes as late as the guarantee allows, but not always: for a
  design whose behaviour depends on the timing, a mix of fast and slow service can be slower still. The random runs of
  the testbench rarely come close to it. For reference, the starting point's worst case is 1000 cycles, with
  or without an upset; its largest observed count is far lower.
- This testbench checks the fault-free part (the credit limit; any `err` fails the run) and reports the largest cycle
  count it observed (see Testbench and cost). Upsets are injected outside it: the design's registers are flipped at
  sampled cycles, and a flip after which the run ends with `done` and a wrong `Y`, exceeds the credit limit, or does
  not end by the design's longest fault-free run fails the design. Harmful flips can be rare, so sampling may miss
  one; it must not exist.
- The protection costs area and is never used in a fault-free run. All of it is counted: registers that always hold the
  same value are not merged for the transistor count.

## Testbench and cost

The testbench runs 6 test cases, each under 16 environment seeds (96 runs), and prints:

- `TB_CYCLES total=<C>`: the **largest** number of cycles from reset release to the first `done` cycle over all runs
  (the worst case the testbench observed, not a sum);
- `TB_READS`, `TB_WRITES`: requests on both read channels and committed writes, summed;
- `TB_RUNSTATS`: mean and maximum cycles per run;
- `TB_SUMMARY`, then `PASS` or `FAIL`.

The cost is stated with the task, not here; the cycles it counts are those of `TB_CYCLES`.

## Starting point

`starting_point.py` is a working, correct Spire design: one `n×n×n` tile engine (`n³ = 64` multipliers),
output-stationary, inner-product order, one outstanding request per read channel, the load, multiply and write
phases strictly one after another. It is one correct design, not a template. `python starting_point.py` writes
`design.v` with top module `accel_core`; `build()` returns the netlist.

For this contract every register of it is there twice, both copies loading the same value, and `err` is high
while a register and its copy differ: an upset is reported in its own cycle. It is the simplest design that
never ends with a wrong `done`, at the cost of a second set of registers and their comparison.
