
## Contract: the credit limit and a bounded run time, also under a single register upset

A particle strike or a supply glitch can invert one flip-flop of the core. In a system of N cores, a core that then
reports a wrong result as finished corrupts the whole computation, and a core that hangs or floods the shared memory
system blocks it; a core that stops in time and says so can be restarted. The core therefore has the extra output
`err`: the core detected a fault and gives up. A run ends at the **first cycle in which `done` or `err` is high**; if
both are high in that cycle, it ended with `err`.

The shared memory system guarantees each core bounded service (**BoundedFair @@D_BOUND@@**): in every @@D_BOUND@@
consecutive cycles, each read channel with an outstanding request gets a response, and `wr_ready` is high at least
once. The testbench's environment (above) always satisfies this. The guarantee is per channel, not per request: one
response in every window, however many requests are outstanding. Every example under Environment satisfies it as long
as no gap is longer than this.

- **At most @@CREDIT@@ outstanding requests per read channel.** A request is outstanding from the cycle after it is
  issued until the cycle its response is valid. At the end of every cycle, after that cycle's response (if any) has
  been delivered and its request (if any) has been issued, at most @@CREDIT@@ requests per read channel may be
  outstanding. The limit holds in every environment the protocol allows, and after an upset until the run ends.
- **`done` means a correct result.** Whenever a run ends with `done`, `Y = X · W`, with or without an upset.
- **Without an upset: `done` within the bound, no false alarm.** Under BoundedFair @@D_BOUND@@ the run ends with
  `done` and `err` stays low. In a slower environment the core may give up with `err` instead of finishing.
- **With an upset: the run ends within the same bound, with `err` or with a correct `done`.** Invert any single
  register bit of the design in any cycle before the run has ended: the run must end with `err`, or with `done` and
  `Y = X · W`, and under BoundedFair @@D_BOUND@@ it must end within the bound. The bound is counted from reset
  release, not from the flip: the system restarts a core that reports `err`, and its schedule gives every core one
  bound for its first attempt. `err` is not required when the flip does no harm. Every register counts, including the
  ones that implement the detection.
- **The bound** is the core's worst case: the largest number of cycles until the run ends that an environment
  satisfying BoundedFair @@D_BOUND@@, an input and at most one upset can force. Often the slowest environment is the
  one in which every response and every write acceptance comes as late as the guarantee allows, but not always: for a
  design whose behaviour depends on the timing, a mix of fast and slow service can be slower still. The random runs of
  the testbench rarely come close to it. For reference, the starting point's worst case is @@SP_BOUND@@ cycles, with
  or without an upset; its largest observed count is far lower.
- This testbench checks the fault-free part (the credit limit; any `err` fails the run) and reports the largest cycle
  count it observed (see Testbench and cost). Upsets are injected outside it: the design's registers are flipped at
  sampled cycles, and a flip after which the run ends with `done` and a wrong `Y`, exceeds the credit limit, or does
  not end by the design's longest fault-free run fails the design. Harmful flips can be rare, so sampling may miss
  one; it must not exist.
- The protection costs area and is never used in a fault-free run. All of it is counted: registers that always hold the
  same value are not merged for the transistor count.
