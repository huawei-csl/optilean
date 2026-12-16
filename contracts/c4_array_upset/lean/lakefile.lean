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
  roots := #[`CoreInterface, `CoreSpec, `D70518109ed_Circuit, `D70518109ed_Proof, `Supervisor, `ArrayCompose,
    `ArrayInstance]
