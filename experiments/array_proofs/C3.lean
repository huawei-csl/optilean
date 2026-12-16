import ArrayCompose
import GoldenCircuit
import D63b6b55d79_Circuit

open SpireSemantics RouterArray

/-- Composition, any router satisfying the slot, and the starting router. -/
def ArrayClaim : Prop :=
  (∀ {σr σc : Type} {d B : Nat} {mr : Machine Interface.Inputs Interface.Outputs σr}
      {mc : Machine CoreInterface.Inputs CoreInterface.Outputs σc},
    RouterGrid.Contract d d mr → d ≤ 18 → AccelCredit.CreditLimit 2 mc →
    AccelBounded.Contract B mc → DoneWithin B (2 * d) mr mc) ∧
  (∀ {σ : Type} {m : Machine Interface.Inputs Interface.Outputs σ} {d : Nat},
    Spec.Correct d m → DoneWithin 888 (2 * d) m D63b6b55d79_Circuit.machine) ∧
  DoneWithin 888 28 GoldenCircuit.machine D63b6b55d79_Circuit.machine
