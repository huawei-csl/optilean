import Lake
open Lake DSL
package spire_array

lean_lib Slot where
  srcDir := "../../contracts/c3_router/lean/slot"
  roots := #[`SpireSemantics, `Interface, `Spec, `GoldenCircuit, `GoldenCircuitProof]

lean_lib Original where
  srcDir := "../../contracts/c3_router/lean/array"
  roots := #[`CoreInterface, `CoreSpec, `AccelCredit, `D63b6b55d79_Circuit, `D63b6b55d79_Proof, `ArrayCompose,
    `ArrayInstance]

lean_lib Generated where
  srcDir := "build"
  roots := #[`ArrayIO, `Kernel, `Layout]

@[default_target]
lean_lib Refinement where
  roots := #[`ArraySpec, `Bridge, `ArrayProof]
