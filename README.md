<p align="center">
  <img src="assets/optilean_logo.png" alt="OptiLean. Smaller by design. Correct by proof." width="640">
</p>

This repository will host the code of the paper

> **[OptiLean: Trusted and Scalable Agentic Hardware Optimization under Formal
> Specifications](https://arxiv.org/abs/2612.16515)**<br>
> Felix Arnold, Giulio Girelli, Ryan Amaudruz, Renzo Andri, Lukas Cavigelli<br>
> Huawei Switzerland

## Try it in the browser

The [OptiLean Array Simulator](https://huawei-csl.github.io/optilean/) runs cores and routers of the paper's
compute-array case study in a 4 × 4 array. Pick a core and a router, run the array, and compare the completion times
with the bounds that the Lean proofs give. The page is a single file that is generated from the designs' netlists and
runs entirely in the browser.

## Coming Soon…

The code is being prepared for release. Watch the repository to be notified when it arrives.

## What OptiLean is

LLM agents can optimize digital hardware rapidly, but their designs may exploit gaps in validation and violate
specifications. OptiLean is an optimization loop with a trusted verification gate: an agent proposes an implementation
and a [Lean](https://lean-lang.org) proof, the gate translates the design to Lean, checks the proof against a fixed
specification, and admits only verified candidates.

To scale verification, OptiLean extends a Python-based RTL language with functional combinators for structured proofs
and introduces hierarchical contract composition. In a compute-array case study, area and completion time improve
while functionality and a bound on the worst-case completion time are formally verified.

## How to cite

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
- [RTLScout](https://arxiv.org/abs/2606.06530), joint agentic code and synthesis optimization for digital circuits.
- [Beyond Equivalence](https://arxiv.org/abs/2612.01783), task-level verification for architectural optimizations
  by LLM agents.
