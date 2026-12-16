-- The array theorem with upsets for the stored designs: any router of the slot `noc_router`, and its starting point,
-- with the stored core `70518109ed` of the slot `accel_core` with the contract C3 (the best proved core of the 2 h
-- run of 2026-11-15 on c3_upset), each core behind a supervisor and the harness's register stage. The instance of
-- ../array/ArrayInstance.lean for this core; Supervisor.lean and ArrayCompose.lean are shared (../array/).
import ArrayCompose
import GoldenCircuitProof
import D70518109ed_Proof

open SpireSemantics

/-! # The 4 x 4 array of the stored core behind a router of the slot, with upsets

`RouterArray.upset_array` needs the router contract with a window of at most 18 cycles at the router's own ports, and
the contract C3 of the core: behind the register stage the core sees that window plus 2, and C3 assumes 20. The slot
counts a router's window `d_r` where the core sees it: `Spec.Correct d_r` holds `d_r ≤ 20` and the router contract with
the window `d_r - 2`. The stored core `70518109ed` has the contract C3 with the bound 1096
(`D70518109ed_Proof.implements`), so every design of the router slot gives an array in which a tile whose core has no
upset is done within 1096 cycles, and a tile whose core has one upset within `2 * 1096 + 2 * d_r + 2`; the slot's
starting point `GoldenCircuit` has the window 14. -/
namespace ArrayInstance

/-- The tiles: the stored core behind a supervisor; `up r c` is the upset of the core of tile `(r, c)`, if any (the
    cycle and the register bit). -/
def tiles (up : Nat → Nat → Option (Nat × Nat)) (r c : Nat) :=
  Supervisor.machine D70518109ed_Circuit.machine D70518109ed_Circuit.flipBit (up r c)

/-- **Any router of the slot with the stored core, with upsets**: a router that meets the slot's spec with a window
    `d_r` (the spec holds `d_r ≤ 20`) gives an array in which, with at most one upset in each core, a tile without an
    upset is done within 1096 cycles and a tile with one within `2 * 1096 + 2 * d_r + 2`, with X · W accepted by the
    stage at the first `done` cycle and stored within `2 * d_r` cycles of it. -/
theorem slot_array_upset {σ : Type} {m : Machine Interface.Inputs Interface.Outputs σ} {d_r : Nat}
    (h : Spec.Correct d_r m) (up : Nat → Nat → Option (Nat × Nat))
    (hup : ∀ r c tf k, up r c = some (tf, k) → k < D70518109ed_Circuit.stateBits) :
    RouterArray.DoneWithin (fun r c => Supervisor.bound 1096 d_r (up r c)) (2 * d_r) m (tiles up) := by
  have hd := h.1
  have hp := RouterArray.window_pos h.2
  have e : d_r - 2 + 2 = d_r := by omega
  have e' : d_r - 2 + (2 * d_r - (d_r - 2)) = 2 * d_r := by omega
  have a := RouterArray.upset_array (dy := 2 * d_r - (d_r - 2)) (h.2.mono (Nat.le_refl _) (by omega)) (by omega)
    D70518109ed_Proof.implements up hup
  rw [e, e'] at a
  exact a

/-- **Without an upset**: every tile is done within 1096 cycles. -/
theorem slot_array {σ : Type} {m : Machine Interface.Inputs Interface.Outputs σ} {d_r : Nat}
    (h : Spec.Correct d_r m) : RouterArray.DoneWithin (fun _ _ => 1096) (2 * d_r) m (tiles (fun _ _ => none)) :=
  slot_array_upset h (fun _ _ => none) (fun _ _ _ _ e => nomatch e)

/-- **The starting point of the router slot with the stored core**: window 14, a tile without an upset done within
    1096 cycles, a tile with one within 2222, X · W stored within 28 cycles of the first `done` cycle. -/
theorem golden_array (up : Nat → Nat → Option (Nat × Nat))
    (hup : ∀ r c tf k, up r c = some (tf, k) → k < D70518109ed_Circuit.stateBits) :
    RouterArray.DoneWithin (fun r c => Supervisor.bound 1096 14 (up r c)) 28 GoldenCircuit.machine (tiles up) :=
  slot_array_upset (d_r := 14) GoldenCircuitProof.implements up hup

end ArrayInstance
