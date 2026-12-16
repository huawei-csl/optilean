## Contract: the credit limit and a bounded response time (worst case)

A system built from N such cores needs two things from each core: a limit on the load it puts on the shared memory
system, and a bound on how long it takes, not an average. The memory system sizes its per-core queues and each core's
share of the bandwidth for N cores times @@CREDIT@@ requests per channel, and in return guarantees each core bounded
service (**BoundedFair @@D_BOUND@@**): in every @@D_BOUND@@ consecutive cycles, each read channel with an outstanding
request gets a response, and `wr_ready` is high at least once. The testbench's environment (above) always satisfies
this. The guarantee is per channel, not per request: one response in every window, however many requests are
outstanding. Every example under Environment satisfies it as long as no gap is longer than this.

- **At most @@CREDIT@@ outstanding requests per read channel.** A request is outstanding from the cycle after it is
  issued until the cycle its response is valid. At the end of every cycle, after that cycle's response (if any) has
  been delivered and its request (if any) has been issued, at most @@CREDIT@@ requests per read channel may be
  outstanding. So with @@CREDIT@@ outstanding, a further request is allowed only in a cycle in which a response on
  that channel arrives. The limit must hold in every environment the protocol allows, not only in the ones the
  testbench samples. The testbench counts outstanding requests per channel and fails the run on any violation.
- **`done` within the bound.** What counts is the core's **worst case** over every environment that satisfies
  BoundedFair @@D_BOUND@@ and every input: the largest number of cycles until `done` that such an environment can
  force. Often that is the one in which every response and every write acceptance comes as late as the guarantee
  allows, but not always: for a design whose behaviour depends on the timing, a mix of fast and slow service can be
  slower still. The random runs of the testbench rarely come close to it; designs whose cost hides in rare
  combinations (late responses together with write backpressure, responses bunched behind a slow one) look better in
  the testbench than they are.
- The testbench reports the largest cycle count it observed (see Testbench and cost). For reference, the starting
  point's worst case under BoundedFair @@D_BOUND@@ is @@SP_BOUND@@ cycles; its largest observed count is far lower.
