-- The array theorem for the stored designs: any router of the slot `noc_router`, and its starting point, with the
-- stored core `63b6b55d79` of the slot `accel_core` (c2_credit_bounded), and the harness's register stage between
-- them.
import ArrayCompose
import GoldenCircuitProof
import D63b6b55d79_Proof

open SpireSemantics

/-! # The 4 x 4 array of the stored core behind a router of the slot

`RouterArray.done_within_windows` needs the router contract with a window of at most 18 cycles at the router's own
ports, and C1 and C2 of the core: behind the register stage the core sees that window plus 2, and C2 assumes 20. The
slot counts a router's window `d_r` where the core sees it: `Spec.Correct d_r` holds `d_r ≤ 20` and the router
contract with the window `d_r - 2`. The stored core `63b6b55d79` was admitted with both contracts in one statement
(`D63b6b55d79_Proof.implements : CoreSpec.Correct 888`, C1 and C2 with the bound 888), so every design of the router
slot gives an array in which every tile is done within 888 cycles; the slot's starting point `GoldenCircuit` has the
window 14. -/
namespace ArrayInstance

/-- **Any router of the slot with the stored core**: a router that meets the slot's spec with a window `d_r` (the spec
    holds `d_r ≤ 20`) gives an array in which every tile is done within 888 cycles, with X · W accepted by the stage at
    the first `done` cycle and stored within `2 * d_r` cycles of it (the proof gives `2 * (d_r - 2)`). -/
theorem slot_array {σ : Type} {m : Machine Interface.Inputs Interface.Outputs σ} {d_r : Nat}
    (h : Spec.Correct d_r m) : RouterArray.DoneWithin 888 (2 * d_r) m D63b6b55d79_Circuit.machine := by
  have hd := h.1
  have e : d_r - 2 + (2 * d_r - (d_r - 2)) = 2 * d_r := by omega
  exact e ▸ RouterArray.done_within_windows (h.2.mono (Nat.le_refl _) (by omega)) (by omega)
    D63b6b55d79_Proof.implements.1 D63b6b55d79_Proof.implements.2

/-- **The starting point of the router slot with the stored core**: window 14, every tile done within 888 cycles, X · W
    stored within 28 cycles of the first `done` cycle. -/
theorem golden_array : RouterArray.DoneWithin 888 28 GoldenCircuit.machine D63b6b55d79_Circuit.machine :=
  slot_array (d_r := 14) GoldenCircuitProof.implements

end ArrayInstance
