<p align="center">
  <img src="assets/optilean_logo.png" alt="OptiLean. Smaller by design. Correct by proof." width="600">
</p>

Code and selected experiments for the paper

> **[OptiLean: Trusted and Scalable Agentic Hardware Optimization under Formal
> Specifications](https://arxiv.org/abs/2612.16515)**<br>
> Felix Arnold, Giulio Girelli, Ryan Amaudruz, Renzo Andri, Lukas Cavigelli<br>
> Huawei Switzerland

**OptiLean lets AI agents optimize hardware while a trusted Lean proof gate
enforces fixed functional and timing specifications.** Hierarchical contracts
let those guarantees scale from individual cores to an entire compute array.

<p align="center">
  <a href="https://huawei-csl.github.io/optilean/"><strong>Try the live simulator ↗</strong></a>
  · <a href="https://arxiv.org/abs/2612.16515">Read the paper</a>
  · <a href="#reproducing-the-single-run-optimization-results">Reproduce the results</a>
</p>

## Browser simulator

<p align="center">
  <a href="https://huawei-csl.github.io/optilean/">
    <picture>
      <source media="(prefers-reduced-motion: reduce)" srcset="assets/array-replay.png">
      <img src="assets/array-replay.gif" alt="OptiLean 4 by 4 compute array. Real read and write traffic, 16 completed cores, and 256 correct output words. The proved router service bound is 10 cycles and the core completion bound is 494 cycles." width="100%">
    </picture>
  </a>
</p>

The [OptiLean Array Simulator](https://huawei-csl.github.io/optilean/) models the
4 × 4 compute array from the paper. Change the core, router and memory service
and see how measured completion time and applicable Lean proof bounds change.
It runs in your browser, with no installation required.

The animation replays the default simulator configuration (seed 1): all 16 cores
finish by cycle **485**, the last word is stored at cycle **492**, and all 256
packed output words are correct. These measured values are distinct from the
proved **494-cycle core-completion bound**, conditional on the router's proven
10-cycle service contract for the fixed-latency ports.

[Static image](assets/array-replay.png) · [Open interactive simulator ↗](https://huawei-csl.github.io/optilean/)

The simulator runs entirely in the browser. `make simulator` uses the local
[Docker image](#docker-image) to generate the standalone page
`build/simulator/index.html` from the designs' netlists.

The [generator](experiments/simulator/build_page.py) translates eight cores and
six routers from Spire to JavaScript. Five designs come from `results/` and the
other nine are [simulator inputs](experiments/simulator/designs/). The
[catalog](experiments/simulator/catalog.json) records the published measurements,
proof bounds and comparison results. The build checks that the generated models,
array harness and catalog still match that record. It does not rerun Lean or
Verilator.

## What OptiLean is

LLM agents can optimize digital hardware rapidly, but their designs may exploit gaps
in validation and violate specifications. In OptiLean, an agent proposes an
implementation and a [Lean](https://lean-lang.org) proof. A trusted verification
gate translates the design to Lean, checks the proof against a fixed specification
and admits only verified candidates.

OptiLean uses [Spire's Design DB](#spire-design-db) to manage specifications
and verification policies and to store admitted designs with their proofs
and measurements.

To scale verification, OptiLean extends a Python-based RTL language with functional combinators for structured proofs
and introduces hierarchical contract composition. In a compute-array case study, area and completion time improve
while functionality and a bound on the worst-case completion time are formally verified.

### From local contracts to an array guarantee

<p align="center">
  <a href="https://huawei-csl.github.io/optilean/">
    <picture>
      <source media="(prefers-reduced-motion: reduce)" srcset="assets/routing-replay.png">
      <img src="assets/routing-replay.gif" alt="A real X memory read request from tile T15 travels west through four routers, then the word returns east. The router service contract proves service within 10 cycles." width="100%">
    </picture>
  </a>
</p>

A router proves a service bound; a core proves its functional and completion
guarantees under that service assumption. The two contracts compose, so the
array does not need one monolithic proof. The trace above isolates the first X
read from tile T15 in the same default configuration; other traffic is omitted.

[Static image](assets/routing-replay.png) · [Router contract](contracts/c3_router/description.md) · [Array proofs](experiments/array_proofs/)

Both animations are generated from the checked-in, netlist-derived browser
simulator, not from a hand-scripted traffic sequence. See
[trace export](experiments/simulator/readme_trace.js) and
[rendering script](experiments/simulator/render_readme.py) to regenerate them.

## Reproducing the single-run optimization results

For each of C1, C2 and C3, the paper compares one optimization run with
the simulation gate and one with the Lean proof gate (Table IV).

The experiments require Linux x86-64, Docker and GNU Make. All commands are relative to the repository root.

A fresh checkout with the prebuilt image is enough to reproduce the results.

```sh
git clone --recurse-submodules https://github.com/huawei-csl/optilean.git
cd optilean
make pull
make check
make counterexample
```

`make check` compares all four generated contracts against their sources, validates
the six archived runs and recomputes the winners, scores and violation counts.
It writes `build/optilean_runs.csv` and `build/optilean_runs.tex` and compares
both files byte-for-byte with the copies in `results/`.

`make counterexample` runs the C1 simulation winner in Verilator and checks
that it finishes in **953 cycles** under a valid traffic pattern. Its admission
tests recorded 948 cycles. Neither command requires a model or an API key.

### Docker image

`make pull` downloads `ghcr.io/huawei-csl/rtlscout:optilean-v1` and tags it
locally as `rtlscout:optilean`. The image includes the EDA tools, Lean,
RTLScout and Spire.

Alternatively, `make image` builds the same local tag from the
[Dockerfile](deps/rtlscout/.devcontainer/Dockerfile.optilean) and the pinned
RTLScout and Spire submodules. An existing checkout can fetch these with
`git submodule update --init --recursive`.

Both setup options require network access. Offline targets never pull an
image. The Make variable `IMAGE` selects a different local tag if needed.

### Experiments

| Command | Description |
|---|---|
| `make table` | Recomputes the winners, scores and violation counts from archived evidence |
| `make array-proofs` | Checks the C3 and C4 composition theorems and their instances with the stored cores |
| `make spire-array` | Proves the complete C3 array from one Spire design and replays it in Verilator |
| `make db` | Restores two Spire Design DBs with all 70 archived entries |
| `make evaluate` | Runs `spire db verify` and `spire db cost` on the six winners under the original policies |
| `make verify` | Replays the six winners, with strict checking for the three Lean submissions |
| `make verify DESIGN=starting` | Checks the starting designs for C1–C4 and replays the six archived starting entries |
| `make measure` | Synthesizes and measures the winners' archived Verilog on ASAP7 |
| `make counterexamples` | Replays all seven C1 timing witnesses and 40 C2 upset witnesses |
| `make check-contracts` | Regenerates the contracts in a temporary directory and reports differences |
| `make contracts` | Writes the four generated contract folders from the editable sources |

Replays and measurements can be filtered by contract (`CONTRACT=c1|c2|c3`),
gate (`GATE=simulation|lean`) and design (`DESIGN=best|starting|all`).
`DESIGN` also accepts a ten-character design ID.

```sh
make verify CONTRACT=c1 GATE=lean DESIGN=63b6b55d79
make verify CONTRACT=c2 GATE=simulation DESIGN=858902c2ac
make measure CONTRACT=c3 DESIGN=all
make verify DESIGN=all JOBS=2
```

`make verify DESIGN=all` includes all 64 submissions and the starting designs.
Each archived design gets a fresh process and a temporary database. A full replay
can take hours. Parallel jobs trade additional RAM and CPU for time.

For `DESIGN=starting` or `all`, Lean verification also checks the current C1–C4
contracts in a dry run of Spire's freeze step. Spire translates each starting design
from Python to Lean. It checks the proofs for the three archived Lean starting
designs separately against their frozen circuits. C4 has no archived run, so
`make verify CONTRACT=c4 DESIGN=starting` checks only its starting design.

The original Lean runs used Lean 4.33.1. Strict replay uses Lean 4.36.0 and
adapts two simplification steps in temporary copies of the archived core proofs.
Spire compares each theorem with its expected statement, replays the export
through the Lean kernel and independently rechecks every `bv_decide` certificate.
`make array-proofs` uses the same checker with [explicit array statements](experiments/array_proofs/).

The [archive guide](results/README.md) describes the original verification policy. These offline
commands execute the bundled sources in a disposable container with networking
disabled. They assume a trusted copy of this repository.

### Spire Design DB

In [Spire's Design DB](https://github.com/huawei-csl/spire-hdl/blob/main/docs/README_design_db.md),
a *slot* groups designs that share a specification and a verification policy.

```sh
make db
make evaluate CONTRACT=c2 GATE=lean DESIGN=70518109ed
```

The two gates use the same contract keys with different verification policies.
`make db` restores the slots `c1`, `c2` and `c3` separately under `build/db/lean`
and `build/db/simulation`. It copies the archived designs without re-admitting
them and reuses existing databases.

With Spire installed, `spire db ls --db build/db/lean` lists the Lean slots and
`spire db show c2 --db build/db/lean` shows the details of the C2 slot.

`make evaluate` creates missing databases automatically and mounts them read-only.
It checks the selected Spire source and any submitted proof under the original
policy (Lean 4.33.1 for Lean runs), then reports area, delay, cycles and cost.
`DESIGN=starting` selects the six archived starting designs. `DESIGN=all` covers
those designs and all 64 submissions.

The same checks are available directly in Spire. With `--design`, both commands
execute the stored Python source and check the resulting design ID. For Lean
submissions, `verify` also loads the stored proof. `--golden` selects the slot's
frozen starting design.

```sh
spire db verify --db build/db/lean --slot c2 --design 70518109ed
spire db cost   --db build/db/lean --slot c2 --design 70518109ed
spire db verify --db build/db/lean --slot c2 --golden
spire db cost   --db build/db/lean --slot c2 --golden
```

`make verify` repeats admission with strict checks for Lean proofs and
compares the results with the archive.

## Contracts and results

| Paper | Contract | Results |
|---|---|---|
| C1 | [Matrix-multiply core](contracts/c1_core/description.md) | [Simulation](results/c1/simulation) · [Lean](results/c1/lean) |
| C2 | [Core with register upsets](contracts/c2_core_upset/description.md) | [Simulation](results/c2/simulation) · [Lean](results/c2/lean) |
| C3 | [Router service window](contracts/c3_router/description.md) | [Simulation](results/c3/simulation) · [Lean](results/c3/lean) |
| C4 | [Array with recovery](contracts/c4_array_upset/description.md) | [Array theorem](contracts/c4_array_upset/lean/array/ArrayInstance.lean) |

The [generators](contracts/README.md) assemble the testbenches, starting
designs, specifications and proofs. The [counterexample witnesses](experiments/counterexample/README.md)
reproduce the reported violations. The [results archive](results/README.md)
includes intermediate designs from all six runs and excludes later optimization
generations.

## Running an optimization

In this example, an agent optimizes the C1 matrix-multiply core and submits
a Lean proof for each candidate design.

A live run requires the [Docker image](#docker-image), Python 3.12 or newer,
the pinned RTLScout and Spire packages, and a model provider credential on
the host. Provider charges may apply.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install ./deps/rtlscout/deps/spire-hdl ./deps/rtlscout
make optimize CONTRACT=c1 GATE=lean MODEL=provider:model MINUTES=10
```

`MODEL=provider:model` identifies a provider and model supported by RTLScout.
`GATE=lean` selects proof-based admission and `GATE=simulation` selects testbench
admission.

The default agent budget is ten minutes. Verifying candidates after the agent
finishes can extend the total run time. The paper used a 120-minute agent
budget, eight CPUs and 16 GB per agent. Designs can vary between runs.

The launcher prints the run directory under `build/runs/`. Within it, `db/`
contains the design database and `work/` contains the agent session. Both
directories are excluded from version control.

### Preparing a slot offline

`make freeze` sets up the contract and starting design without contacting a
model provider. It requires Docker and Python 3.12 or newer on the host.

```sh
make freeze CONTRACT=c1 GATE=lean
```

Each invocation creates a separate run directory and leaves the archive
untouched. This step is optional because `make optimize` prepares its own slot.

### Verification and isolation

For Lean runs, the agent uses `basic` checks for feedback while it explores
designs in a temporary copy of the database. After the agent finishes, the
judge applies `strict` checks to each candidate before admission. Only the
judge can add designs to the run database.

Before the run, the launcher checks that the image's RTLScout and Spire
Python sources match the local submodules. The host uses that image ID
to start containers on demand for four roles.

| Role | Proof check | Responsibility |
|---|---|---|
| Agent | `basic` | Proposes designs, compiles proofs and checks that each theorem matches the expected statement and uses only allowed axioms. |
| Elaborator | — | Runs the submitted Python in isolation and returns Spire IR as JSON. |
| Judge | `strict` | Independently checks the exported proof against the frozen contract, measures the design and decides admission. |
| Builder | — | Compiles and exports the submitted proof in isolation at the judge's request. |

For each submitted design, the elaborator finishes before the judge starts.
If the judge requests a proof build, the host starts a separate builder
while the judge stays active. The judge then replays the exported proof
in the Lean kernel and verifies any SAT certificates.

## Citation

```bibtex
@misc{arnold2026optilean,
  title         = {{OptiLean}: Trusted and Scalable Agentic Hardware Optimization under Formal Specifications},
  author        = {Arnold, Felix and Girelli, Giulio and Amaudruz, Ryan and Andri, Renzo and Cavigelli, Lukas},
  year          = {2026},
  eprint        = {2612.16515},
  archivePrefix = {arXiv},
  primaryClass  = {cs.AR},
  url           = {https://arxiv.org/abs/2612.16515}
}
```

## Related projects

- [Spire HDL](https://github.com/huawei-csl/spire-hdl), the Python hardware description language OptiLean builds on.
- [RTLScout](https://github.com/huawei-csl/rtlscout), joint agentic code and synthesis optimization for digital circuits.
- [Beyond Equivalence](https://github.com/huawei-csl/task-level-optimization), task-level verification for architectural optimizations
  by LLM agents.

## License

The OptiLean software is released under the [BSD-3-Clause-Clear license](LICENSE).
