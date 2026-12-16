import Lake
open Lake DSL

package accel

@[default_target]
lean_lib Accel where
  srcDir := "slot"
  roots := #[`SpireSemantics, `Interface, `Spec, `GoldenCircuit, `GoldenCircuitProof]
