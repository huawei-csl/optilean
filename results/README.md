# Single-run optimization results

For each of [C1](c1), [C2](c2) and [C3](c3), the archive contains one run
with the simulation gate and one with the Lean proof gate (Table IV).
Each run includes the starting design and all admitted designs.

The table shows how many admitted designs had at least one known contract
violation. The counts exclude starting designs.

| Contract | Simulation gate | Lean proof gate |
|---|---:|---:|
| C1 · Matrix-multiply core | 7 of 12 | 0 of 8 |
| C2 · Core with register upsets | 1 of 8 | 0 of 11 |
| C3 · Router service window | 0 of 16 | 0 of 9 |

The comparison uses the Lean run’s starting design as the common baseline.
The simulation gate records the maximum it observed.
The Lean gate checks a claimed bound. Admission by simulation can therefore be
followed by a counterexample. Zero observed violations alone gives no proof.

## Inside a run

- `run.json` records the run identifier, software revisions, budget,
  reported cost and the ordered list of admissions. Agent time excludes promotion.
  The published metadata omits model and provider names. Each run identifier
  uses `proprietary` in place of the model name.
- `slot/` contains the frozen verification policy, starting design, testbench,
  vectors, gate log and, for Lean, the historical specification and starting design's proof.
- `designs/<id>/` contains the Python implementation, any local helper modules,
  Verilog, AAG, metrics, provenance and, where applicable, Lean circuit and proof.
  The last component of a Spire identifier is its ten-character directory name.
- `adversarial.json` holds the recorded post-admission results by ID. The table
  command recomputes scores and counts from these files and the design metrics.

These portable records omit machine paths, duplicate database indices, raw tool logs,
build caches, private workspaces and transcripts. Replay creates a temporary Spire
slot and restores the earlier design IDs. It leaves the original records intact.

## Interpretation

The [C1 simulation winner](c1/simulation/designs/c6c5a82dad) takes 953 cycles on a
traffic pattern outside the admission tests. Its recorded maximum was 948.
The [C2 intermediate design](c2/simulation/designs/858902c2ac) detects an upset one
cycle late in 40 cases. Its bound was 659 cycles. Neither finding changes which design
ranked first at admission. The C3 Lean designs `559b79b152` and `b0630f4c38` tie.
The paper breaks ties by sorted design ID.

The historical Lean files use 4.33.1. Strict replay rechecks proofs for submissions
and starting designs using 4.36.0. For the 19 core submissions and two core starting
proofs it adjusts two simplification steps in temporary copies to account for
the changed simplifier. Router proofs need no edits.
The proof statements and circuit translations are compared against the archive.
Strict replay is an additional check performed after the experiments.

The [CSV](optilean_runs.csv) uses the published run identifiers. The
[LaTeX fragment](optilean_runs.tex) is unchanged from the paper and uses its
macros and original generator label. Use `make table` to reproduce both in `build/`.
