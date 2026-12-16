import ArrayCompose
import GoldenCircuit
import D70518109ed_Circuit

open SpireSemantics RouterArray D70518109ed_Circuit

abbrev Upsets := Nat → Nat → Option (Nat × Nat)
def validUpsets (up : Upsets) (n : Nat) := ∀ r c t k, up r c = some (t, k) → k < n
def coreTiles (up : Upsets) (r c : Nat) := Supervisor.machine machine flipBit (up r c)

/-- Composition with upsets, the slot with and without upsets, and the starting router. -/
def ArrayClaim : Prop :=
  (∀ {σr σ : Type} {mr : Machine Interface.Inputs Interface.Outputs σr}
      {m : Machine CoreInterface.Inputs CoreInterface.Outputs σ} {flip : σ → Nat → σ}
      {B n d dy : Nat},
    RouterGrid.Contract d dy mr → d ≤ 18 → AccelUpset.Contract B m n flip →
    ∀ up : Upsets, validUpsets up n →
    DoneWithin (fun r c => Supervisor.bound B (d + 2) (up r c)) (d + dy) mr
      (fun r c => Supervisor.machine m flip (up r c))) ∧
  (∀ {σ : Type} {m : Machine Interface.Inputs Interface.Outputs σ} {d : Nat},
    Spec.Correct d m → ∀ up : Upsets, validUpsets up stateBits →
    DoneWithin (fun r c => Supervisor.bound 1096 d (up r c)) (2 * d) m (coreTiles up)) ∧
  (∀ {σ : Type} {m : Machine Interface.Inputs Interface.Outputs σ} {d : Nat},
    Spec.Correct d m → DoneWithin (fun _ _ => 1096) (2 * d) m (coreTiles (fun _ _ => none))) ∧
  (∀ up : Upsets, validUpsets up stateBits →
    DoneWithin (fun r c => Supervisor.bound 1096 14 (up r c)) 28 GoldenCircuit.machine (coreTiles up))
