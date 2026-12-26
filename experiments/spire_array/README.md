# OptiLean matmul from one Spire array

[`ComputeArray`](array.py) builds a 4×4 array with `GenerateFor`. Each tile has a core, a router, registered
read paths and a one-entry write buffer. All inter-router links are registered. A single call to
`ComputeArray().to_ir()` supplies both the Verilog and the Lean machine used for the proof.

## What Lean proves

[`fullArray`](ArrayProof.lean) proves [`ArraySpec.Claim`](ArraySpec.lean) for one fault-free frame from reset,
for every choice of input matrices. Each of the 16 tiles computes its own 8×8 matrix product with
signed 4-bit operands. Each of its 16 output words packs four signed 11-bit results, lowest column first.

| Time from reset release | Guarantee |
| --- | --- |
| First `done` at cycle `t ≤ 888` | The tile keeps `done` high from this cycle onward. |
| Cycle `t + 28` and later | Every Y word for that tile holds its correct value. |
| Cycle 916 and later | All 256 words across the array are correct simultaneously. |

Cycle 0 is the initial state before the first active edge. A write observed in cycle `u` is included
in memory at cycle `u + 1`. A consumer of Y must allow time for buffered and in-flight writes after `done`.

## Memory boundary

The memories are external. [ArraySpec.lean](ArraySpec.lean) uses the published OptiLean `xmem`, `wmem` and
`ymem` functions. X reads leave the west edge by row and W reads leave the north edge by column.
The hop field selects the other tile coordinate. Memory returns the selected word combinationally.
The array registers the response data, valid bit and hop count. Lean checks that the observable outputs
are independent of same-cycle memory inputs, so the feedback is well defined.

Valid Y writes leave the east edge of row `r` and go to tile `(r, 3 - hop)`. The proof derives each
tile's write history from these output pins. The bounds assume this memory timing and a single run
without further resets. They do not cover additional memory stalls, faults or multiple frames.

## How the proof connects to the hardware

1. [leaves.py](leaves.py) loads the [C1 core](../../results/c1/lean/designs/63b6b55d79/design.py)
   and [C3 router](../../contracts/src/router/router.py) from this repository.
   [array.py](array.py) emits `build/ComputeArray.v`, `build/ArrayIO.lean` and `build/ArrayRTL.lean`.
   The proof compiles `build/Kernel.lean`, which omits the costly automatic `@[ext]` lemmas on
   structures. All machine definitions are unchanged.
2. [layout.py](layout.py) maps the published model's state to the 432 parent registers and two
   arrays of child states. [Bridge.lean](Bridge.lean) proves reset, output and one-step agreement.
   This checks the actual wiring, including the write-buffer control and two-bit hop decrement.
3. [ArrayProof.lean](ArrayProof.lean) lifts this relation to every cycle and applies OptiLean's
   `ArrayInstance.golden_array`. It proves that a finished core accepts no further writes and
   uses that fact to show that the delivered results stay correct indefinitely.
4. [check.py](check.py) builds the statement separately from the proof, checks the exported theorem,
   rechecks the certificates and runs kernel replay. The formal guarantee targets the emitted Lean
   machine. The Verilog comparison is a simulation check.

## Reproduce

With the [OptiLean image](../../README.md#docker-image) available, run this from the repository root.

```sh
make spire-array
```

If you need the image, run `make pull` once. The first array run uses Git to fetch
[Spire 0.6.0](https://github.com/huawei-csl/spire-hdl/commit/cca7de24eb5b8cc149590ff81c02fe5985d7ac13)
into `build/`. Only this command mounts that source read-only and adds it to the container's
`PYTHONPATH`. Your Python environment, Docker image and archived submodules stay unchanged.

The container runs offline. It checks the Lean proof, compares Python and Verilator simulations
and confirms that Lean rejects a deliberate wiring error. The checker log is in
`build/spire-array/build/check/report.txt` and the generated Verilog is in
`build/spire-array/build/ComputeArray.v`.

### Optional local run

Use a separate Python 3.13 environment with Git, Lean 4.36.0 (including `leanexport` and
`leanchecker`) and Verilator 5.040. The local checker runs with `sandbox=False`, so use trusted sources.

```bash
python -m pip install "spire-hdl @ git+https://github.com/huawei-csl/spire-hdl.git@cca7de24eb5b8cc149590ff81c02fe5985d7ac13"
experiments/spire_array/run.sh --rtl
(cd experiments/spire_array && lake env lean Audit.lean)
```

Omit `--rtl` to skip Verilator. Use `--seed N` to change the simulation inputs.
The proof is independent of the seed. Local outputs go to `experiments/spire_array/build/`.

The negative test swaps two X responses in a separate IR and requires Lean to reject exactly the
parent-register equality in `advance_encode`. It leaves the original generated machine intact.

## Verified run

The checker accepted `fullArray`, rechecked 254 certificates, reported three standard axioms and
passed kernel replay. With seed 2026 the last tile asserted `done` at cycle 554 and the last Y write
reached memory at cycle 561. The independent Python multiplication matched all 256 words. Verilator
matched all 56 output ports on every cycle from 0 through 916. The swapped-response test also passed.
