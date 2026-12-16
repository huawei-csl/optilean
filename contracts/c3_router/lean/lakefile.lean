import Lake
open Lake DSL

package accel

@[default_target]
lean_lib Accel where
  srcDir := "slot"
  roots := #[`SpireSemantics, `Interface, `Spec, `GoldenCircuit, `GoldenCircuitProof]

@[default_target]
lean_lib AccelArray where
  srcDir := "array"
  roots := #[`CoreInterface, `CoreSpec, `AccelCredit, `D63b6b55d79_Circuit, `D63b6b55d79_Proof, `ArrayCompose,
    `ArrayInstance]
