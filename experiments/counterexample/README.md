# Timing and register upset witnesses

`make counterexample` compiles the archived C1 simulation winner with Verilator
and replays a scripted environment. Its result is correct, but it takes 953
cycles. Admission had recorded a maximum of 948.

`make counterexamples` checks one traffic pattern per affected C1 design and
all 40 late detections for C2 design `858902c2ac`. The latter is an intermediate design.
The testbench inverts a single register bit on the cycle when the done flag would
rise. Error detection occurs at cycle 660 and exceeds the recorded 659 cycles.

- [c1.csv](witnesses/c1.csv) pairs each design with its bound, observed latency
  and vector length. Its matching hex file supplies the traffic pattern.
- [c2.csv](witnesses/c2.csv) identifies each environment, test case, bit index,
  traffic vector, source campaign, register and original case number.
  The testbench reads [c2.dat](witnesses/c2.dat) and the supplied hex files.
  The register order comes from Spire's Lean bridge. Replay checks each selected
  name against that mapping before injecting the fault.

All runs use the archived Verilog. The testbench checks the environment
constraints as well as the expected failures. These witnesses reproduce the
positive findings. The much larger discovery campaigns are outside this package.
