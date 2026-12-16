import Spec
import AccelCreditProof
import AccelBoundedProof
open SpireSemantics Interface AccelTask GoldenCircuit AccelCircuit AccelProof AccelBounded AccelBoundedProof AccelUpset

/-! # The C3 starting point meets C3 (AccelUpset.Contract) with the declared bound 1000

The starting point is the golden with every register twice: a register `x` and its copy `x_c` load the same value, and
`err` is high while any register differs from its copy. Its controller is the golden's, so the task proof (AccelProof),
the credit limit (AccelCreditProof) and the bound (AccelBoundedProof: `done` by cycle 1000 under `BoundedFair 20`)
carry over unchanged; only the circuit facts are the circuit's own (`issue_next` also names the copies, plus `Good`
and `err`).

- `Safe`: the golden's (`golden_safe`). `Stops`: the golden's liveness, with `done`. `CreditLimit`: the golden's.
- `DoneNoErrWithin`: fault-free, every state of a run is `Good` (every register equals its copy), so `err` is low; and
  `done` rises by cycle 1000.
- The three upset clauses: an upset of a `Good` state breaks `Good`, whichever register or copy it hits, so `err` is
  high in the cycle of the upset: the run ends there, with `err` (`upset_of_err_at_once`). That cycle is within the
  bound because the fault-free run had not ended before it, and the queues are those of the fault-free run. -/
namespace AccelUpsetProof

/-- A design whose `err` is high in the cycle of every upset satisfies the three upset clauses, given the fault-free
    credit limit and bound: the run ends in the cycle of the upset, with `err`. -/
theorem upset_of_err_at_once {σ : Type} {m : Machine Inputs Outputs σ} {n : Nat} {flipBit : σ → Nat → σ} {B : Nat}
    (hc : AccelCredit.CreditLimit 2 m) (hd : DoneNoErrWithin B m)
    (h : ∀ X W env t k, k < n →
      (m.out (flipBit (run m X W env t).s k) (inputs X W (upset m flipBit X W env t k) (env t))).err = 1#1) :
    UpsetSafe m n flipBit ∧ UpsetCredit 2 m n flipBit ∧ UpsetWithin m n flipBit B := by
  have h0 : ∀ X W env t k, k < n → StopsAt m X W (fun u => env (t + u)) (upset m flipBit X W env t k) 0 := by
    intro X W env t k hk
    exact Or.inr (by simpa [runFrom, upset] using h X W env t k hk)
  have hz : ∀ X W env t k, k < n → ∀ j,
      (∀ i, i < j → ¬ StopsAt m X W (fun u => env (t + u)) (upset m flipBit X W env t k) i) → j = 0 := by
    intro X W env t k hk j hfirst
    rcases Nat.eq_zero_or_pos j with h' | h'
    · exact h'
    · exact absurd (h0 X W env t k hk) (hfirst 0 h')
  refine ⟨?_, ?_, ?_⟩
  · intro X W env t k hk _ j _ hfirst
    have hj := hz X W env t k hk j hfirst
    subst hj
    exact Or.inl (by simpa [runFrom, upset] using h X W env t k hk)
  · intro X W env t k hk _ j hfirst
    have hj := hz X W env t k hk j hfirst
    subst hj
    exact hc X W env t
  · intro X W env t k hk hb hrun
    obtain ⟨t0, ht0, hdone, -⟩ := hd X W env hb
    have ht : t ≤ t0 := by
      rcases Nat.lt_or_ge t0 t with hlt | hge
      · exact absurd hdone (hrun t0 hlt).1
      · exact hge
    exact ⟨0, by omega, h0 X W env t k hk⟩

/-! ## Fault-free: every register equals its copy, and `err` is low -/

theorem good_run (X W : Mat) (env : Nat → Choice) : ∀ t, Good (run M X W env t).s
  | 0 => good_init
  | t + 1 => by
    show Good (step M X W (run M X W env t) (env t)).s
    rw [step_s]; exact good_next _ _

theorem no_errAt (X W : Mat) (env : Nat → Choice) (t : Nat) : ¬ ErrAt M X W env t := by
  intro he
  have h1 : (out (run M X W env t).s (inputs X W (run M X W env t) (env t))).err = 1#1 := he
  rw [no_err_of_good _ _ (good_run X W env t)] at h1
  exact absurd h1 (by decide)

theorem golden_stops : Stops M := fun X W env hf =>
  let ⟨t, hd⟩ := golden_live X W env hf
  ⟨t, Or.inl hd⟩

theorem golden_done_no_err : DoneNoErrWithin 1000 M := fun X W env hb =>
  ⟨S 20 88, by rw [S_20]; exact Nat.le_refl _, done_by X W env 20 hb, fun u _ => no_errAt X W env u⟩

/-! ## An upset: the hit register differs from its copy, and `err` is high -/

/-- One inverted bit changes a word. -/
theorem xor_twoPow_ne {w : Nat} (x : BitVec w) {j : Nat} (hj : j < w) : x ^^^ BitVec.twoPow w j ≠ x := by
  intro e
  have := congrArg (fun v => v.getLsbD j) e
  simp [hj] at this

/-- Equal words differ after one bit of the first, or of the second, is inverted. -/
theorem flip_l {w : Nat} {x y : BitVec w} {j : Nat} (hj : j < w) (h : x = y) : x ^^^ BitVec.twoPow w j ≠ y :=
  fun e => xor_twoPow_ne x hj (e.trans h.symm)
theorem flip_r {w : Nat} {x y : BitVec w} {j : Nat} (hj : j < w) (h : x = y) : x ≠ y ^^^ BitVec.twoPow w j :=
  fun e => xor_twoPow_ne y hj (e.symm.trans h)

/-- One step of `flip_bad`: the upset hits the register whose bits end below `b` (then `t` is the contradiction), or
    `hb` moves on to the next register of `flipBit`. -/
local macro "upset_case " k:ident hb:ident b:num " => " t:term : tactic => `(tactic| (
  by_cases h : $k < $b
  · rw [if_pos h] at $hb:ident; exact $t
  rw [if_neg h] at $hb:ident))

/-- An upset of any register bit breaks `Good`: one case per register of `flipBit`, in its order. -/
theorem flip_bad (s : State) (k : Nat) (hg : Good s) (hk : k < stateBits) : ¬ Good (flipBit s k) := by
  simp only [stateBits] at hk
  intro hb
  unfold flipBit at hb
  upset_case k hb 3 => flip_l (by omega) hg.state hb.state
  upset_case k hb 5 => flip_l (by omega) hg.row hb.row
  upset_case k hb 6 => flip_l (by omega) hg.got_a hb.got_a
  upset_case k hb 7 => flip_l (by omega) hg.got_w hb.got_w
  upset_case k hb 8 => flip_l (by omega) hg.tj hb.tj
  upset_case k hb 9 => flip_l (by omega) hg.ti hb.ti
  upset_case k hb 10 => flip_l (by omega) hg.tl hb.tl
  upset_case k hb 186 => flip_l (by omega) hg.acc hb.acc
  upset_case k hb 202 => flip_l (by omega) hg.a_buf0 hb.a_buf0
  upset_case k hb 218 => flip_l (by omega) hg.a_buf1 hb.a_buf1
  upset_case k hb 234 => flip_l (by omega) hg.a_buf2 hb.a_buf2
  upset_case k hb 250 => flip_l (by omega) hg.a_buf3 hb.a_buf3
  upset_case k hb 266 => flip_l (by omega) hg.b_buf0 hb.b_buf0
  upset_case k hb 282 => flip_l (by omega) hg.b_buf1 hb.b_buf1
  upset_case k hb 298 => flip_l (by omega) hg.b_buf2 hb.b_buf2
  upset_case k hb 314 => flip_l (by omega) hg.b_buf3 hb.b_buf3
  upset_case k hb 317 => flip_r (by omega) hg.state hb.state
  upset_case k hb 318 => flip_r (by omega) hg.ti hb.ti
  upset_case k hb 319 => flip_r (by omega) hg.tj hb.tj
  upset_case k hb 320 => flip_r (by omega) hg.tl hb.tl
  upset_case k hb 322 => flip_r (by omega) hg.row hb.row
  upset_case k hb 323 => flip_r (by omega) hg.got_a hb.got_a
  upset_case k hb 324 => flip_r (by omega) hg.got_w hb.got_w
  upset_case k hb 340 => flip_r (by omega) hg.a_buf0 hb.a_buf0
  upset_case k hb 356 => flip_r (by omega) hg.a_buf1 hb.a_buf1
  upset_case k hb 372 => flip_r (by omega) hg.a_buf2 hb.a_buf2
  upset_case k hb 388 => flip_r (by omega) hg.a_buf3 hb.a_buf3
  upset_case k hb 404 => flip_r (by omega) hg.b_buf0 hb.b_buf0
  upset_case k hb 420 => flip_r (by omega) hg.b_buf1 hb.b_buf1
  upset_case k hb 436 => flip_r (by omega) hg.b_buf2 hb.b_buf2
  upset_case k hb 452 => flip_r (by omega) hg.b_buf3 hb.b_buf3
  upset_case k hb 628 => flip_r (by omega) hg.acc hb.acc
  omega

/-- `err` is high in every state that is not `Good`. -/
theorem err_of_not_good (s : State) (i : Inputs) (h : ¬ Good s) : (out s i).err = 1#1 := by
  have two : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide
  rcases two (out s i).err with e | e
  · exact absurd (good_of_no_err s i e) h
  · exact e

/-- `err` is high in the cycle of every upset of a fault-free run. -/
theorem err_at_upset (X W : Mat) (env : Nat → Choice) (t k : Nat) (hk : k < stateBits) :
    (M.out (flipBit (run M X W env t).s k) (inputs X W (upset M flipBit X W env t k) (env t))).err = 1#1 :=
  err_of_not_good (flipBit (run M X W env t).s k) (inputs X W (upset M flipBit X W env t k) (env t))
    (flip_bad _ k (good_run X W env t) hk)

/-- **The C3 starting point meets the C3 contract with the declared bound 1000**, for its generated state bits and
    `flipBit`. -/
theorem golden_contract :
    AccelUpset.Contract 1000 GoldenCircuit.machine GoldenCircuit.stateBits GoldenCircuit.flipBit :=
  ⟨golden_safe, golden_stops, AccelCreditProof.golden_credit, golden_done_no_err,
    upset_of_err_at_once AccelCreditProof.golden_credit golden_done_no_err err_at_upset⟩

end AccelUpsetProof
