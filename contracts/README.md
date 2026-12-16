# Contracts

Each directory is a complete benchmark. Start with its `description.md`. The formal
contract is `lean/slot/Spec.lean`, the starting design is `context/starting_point.py`
and its proof is `lean/slot/GoldenCircuitProof.lean`.

| Paper | Folder | Original identifier | Task |
|---|---|---|---|
| C1 | [c1_core](c1_core) | `c2_credit_bounded` | Matrix multiplication with at most two outstanding requests per read channel and a completion bound |
| C2 | [c2_core_upset](c2_core_upset) | `c3_upset` | C1 with a single register upset and error reporting |
| C3 | [c3_router](c3_router) | `c6c_router` | Bounded service for an array with C1 core `63b6b55d79` |
| C4 | [c4_array_upset](c4_array_upset) | `c7c_router_upset` | Composition with C2 core `70518109ed` and a supervisor that restarts a failed core |

The archived tasks predate the paper's numbering. Metadata, task text and some proof comments retain
the original identifiers and source labels so the generation checks can compare the frozen inputs exactly.
C3 and C4 include an array theorem under `lean/array/`. C4 uses the C3 router contract and has no
separate optimization run.

## Regenerating the benchmarks

Edit the sources in [src](src) or the generators. From the repository root, run
`make contracts` to regenerate the four folders and `make check-contracts` to compare
them against a fresh generation in temporary storage. The latter also reports unexpected
files. Both commands use the same ASAP7 settings as the paper.

- [gen_benchmarks.py](gen_benchmarks.py) combines the two starting cores, test vectors, Verilator
  harness and Lean sources. The proof arguments are written in the source modules.
- [gen_router.py](gen_router.py) builds the router benchmark and embeds the fixed core in its testbench.
- [gen_router_upset.py](gen_router_upset.py) reuses the router specification and adds register upsets and recovery.

The current generated proofs use Lean 4.36.0. The historical records under
`results/` keep the original Lean 4.33.1 files. Spire translates the starting circuit again when
it freezes a slot, so its generated circuit need not have identical text to the source benchmark.
