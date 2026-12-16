import GoldenCircuit
-- C3 variant: the starting point has every register twice (`x` and its copy `x_c`) and the `err` output.
import Std.Tactic.BVDecide
open SpireSemantics Interface

namespace AccelCircuit
open GoldenCircuit

/-- Unsigned comparison as a bit-vector equality, so `bv_decide` sees no integer casts. -/
theorem cmpEq_uu {wa wb : Nat} (a : BitVec wa) (b : BitVec wb) :
    cmpEq false false a b = BitVec.ofBool (a.setWidth (wa + wb) == b.setWidth (wa + wb)) := by
  have ha : a.toNat < 2 ^ (wa + wb) := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) (by omega))
  have hb : b.toNat < 2 ^ (wa + wb) := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega))
  have e : (a.setWidth (wa + wb) = b.setWidth (wa + wb)) ↔ a.toNat = b.toNat := by
    rw [BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have : (a.setWidth (wa + wb) == b.setWidth (wa + wb)) = decide (a.toNat = b.toNat) := by
    by_cases h : a.toNat = b.toNat
    · simp [h, e.mpr h]
    · have h2 : ¬ (a.setWidth (wa + wb) = b.setWidth (wa + wb)) := fun x => h (e.mp x)
      simp [h, h2]
  rw [this]; simp only [cmpEq, toZ, Bool.false_eq_true, ite_false]; congr 1; exact decide_eq_decide.mpr Int.ofNat_inj

/-- Unsigned `≠`, likewise (the comparison of a register with its copy). -/
theorem cmpNe_uu {wa wb : Nat} (a : BitVec wa) (b : BitVec wb) :
    cmpNe false false a b = BitVec.ofBool (!(a.setWidth (wa + wb) == b.setWidth (wa + wb))) := by
  have inj : ∀ p q : Bool, BitVec.ofBool p = BitVec.ofBool q → p = q := by decide
  have h := inj _ _ (cmpEq_uu a b)
  simp only [cmpNe, ne_eq, decide_not, h]

macro "circ" : tactic => `(tactic| (
  simp only [GoldenCircuit.out, GoldenCircuit.next, cmpEq_uu, cmpNe_uu]
  try spire_unfold
  all_goals bv_decide))

/-! ## Outputs -/
theorem out_rda_req (s : State) (i : Inputs) : (out s i).rda_req = (if s.state = 0#3 then 1#1 else 0#1) := by circ
theorem out_rdw_req (s : State) (i : Inputs) : (out s i).rdw_req = (if s.state = 0#3 then 1#1 else 0#1) := by circ
theorem out_rda_addr (s : State) (i : Inputs) : (out s i).rda_addr = s.ti ++ s.row ++ s.tl := by circ
theorem out_rdw_addr (s : State) (i : Inputs) : (out s i).rdw_addr = s.tl ++ s.row ++ s.tj := by circ
theorem out_wr_valid (s : State) (i : Inputs) : (out s i).wr_valid = (if s.state = 3#3 then 1#1 else 0#1) := by circ
theorem out_wr_addr (s : State) (i : Inputs) : (out s i).wr_addr = s.ti ++ s.row ++ s.tj := by circ
theorem out_done (s : State) (i : Inputs) : (out s i).done = (if s.state = 4#3 then 1#1 else 0#1) := by circ

theorem out_wr_data0 (s : State) (i : Inputs) (h : s.row = 0#2) :
    (out s i).wr_data = s.acc.extractLsb' 0 44 := by circ
theorem out_wr_data1 (s : State) (i : Inputs) (h : s.row = 1#2) :
    (out s i).wr_data = s.acc.extractLsb' 44 44 := by circ
theorem out_wr_data2 (s : State) (i : Inputs) (h : s.row = 2#2) :
    (out s i).wr_data = s.acc.extractLsb' 88 44 := by circ
theorem out_wr_data3 (s : State) (i : Inputs) (h : s.row = 3#2) :
    (out s i).wr_data = s.acc.extractLsb' 132 44 := by circ

/-! ## ISSUE (state 0): request one row of X and of W, then wait -/
/-- The state after an ISSUE cycle: the controller state changes, and every copy has loaded its register's value. -/
abbrev issueState (s : State) : State :=
  { s with state := 1#3, state_c := 1#3, ti_c := s.ti, tj_c := s.tj, tl_c := s.tl, row_c := s.row, got_a_c := s.got_a,
           got_w_c := s.got_w, a_buf0_c := s.a_buf0, a_buf1_c := s.a_buf1, a_buf2_c := s.a_buf2, a_buf3_c := s.a_buf3,
           b_buf0_c := s.b_buf0, b_buf1_c := s.b_buf1, b_buf2_c := s.b_buf2, b_buf3_c := s.b_buf3, acc_c := s.acc }

set_option maxHeartbeats 1000000 in -- one goal per register and per copy, each over the whole circuit
theorem issue_next (s : State) (i : Inputs) (h : s.state = 0#3) : next s i = issueState s := by
  apply State.ext <;> circ

/-! ## WAIT (state 1): capture each response in the cycle it is valid; when both rows are in, go on -/
theorem wait_frame (s : State) (i : Inputs) (h : s.state = 1#3) :
    (next s i).ti = s.ti ∧ (next s i).tj = s.tj ∧ (next s i).tl = s.tl ∧ (next s i).acc = s.acc := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> circ
theorem wait_got_a (s : State) (i : Inputs) (h : s.state = 1#3) : (next s i).got_a =
    (if (s.got_a = 1#1 ∨ i.rda_valid = 1#1) ∧ (s.got_w = 1#1 ∨ i.rdw_valid = 1#1) then 0#1
     else if i.rda_valid = 1#1 then 1#1 else s.got_a) := by circ
theorem wait_got_w (s : State) (i : Inputs) (h : s.state = 1#3) : (next s i).got_w =
    (if (s.got_a = 1#1 ∨ i.rda_valid = 1#1) ∧ (s.got_w = 1#1 ∨ i.rdw_valid = 1#1) then 0#1
     else if i.rdw_valid = 1#1 then 1#1 else s.got_w) := by circ
theorem wait_row (s : State) (i : Inputs) (h : s.state = 1#3) : (next s i).row =
    (if (s.got_a = 1#1 ∨ i.rda_valid = 1#1) ∧ (s.got_w = 1#1 ∨ i.rdw_valid = 1#1) then s.row + 1#2 else s.row) := by
  circ
theorem wait_state (s : State) (i : Inputs) (h : s.state = 1#3) : (next s i).state =
    (if (s.got_a = 1#1 ∨ i.rda_valid = 1#1) ∧ (s.got_w = 1#1 ∨ i.rdw_valid = 1#1) then
      (if s.row = 3#2 then 2#3 else 0#3) else 1#3) := by circ
theorem wait_a_buf0 (s : State) (i : Inputs) (h : s.state = 1#3) : (next s i).a_buf0 =
    (if i.rda_valid = 1#1 ∧ s.row = 0#2 then i.rda_data else s.a_buf0) := by circ
theorem wait_b_buf0 (s : State) (i : Inputs) (h : s.state = 1#3) : (next s i).b_buf0 =
    (if i.rdw_valid = 1#1 ∧ s.row = 0#2 then i.rdw_data else s.b_buf0) := by circ
theorem wait_a_buf1 (s : State) (i : Inputs) (h : s.state = 1#3) : (next s i).a_buf1 =
    (if i.rda_valid = 1#1 ∧ s.row = 1#2 then i.rda_data else s.a_buf1) := by circ
theorem wait_b_buf1 (s : State) (i : Inputs) (h : s.state = 1#3) : (next s i).b_buf1 =
    (if i.rdw_valid = 1#1 ∧ s.row = 1#2 then i.rdw_data else s.b_buf1) := by circ
theorem wait_a_buf2 (s : State) (i : Inputs) (h : s.state = 1#3) : (next s i).a_buf2 =
    (if i.rda_valid = 1#1 ∧ s.row = 2#2 then i.rda_data else s.a_buf2) := by circ
theorem wait_b_buf2 (s : State) (i : Inputs) (h : s.state = 1#3) : (next s i).b_buf2 =
    (if i.rdw_valid = 1#1 ∧ s.row = 2#2 then i.rdw_data else s.b_buf2) := by circ
theorem wait_a_buf3 (s : State) (i : Inputs) (h : s.state = 1#3) : (next s i).a_buf3 =
    (if i.rda_valid = 1#1 ∧ s.row = 3#2 then i.rda_data else s.a_buf3) := by circ
theorem wait_b_buf3 (s : State) (i : Inputs) (h : s.state = 1#3) : (next s i).b_buf3 =
    (if i.rdw_valid = 1#1 ∧ s.row = 3#2 then i.rdw_data else s.b_buf3) := by circ

/-! ## MAC (state 2): one tile multiply-accumulate; the PE, element by element -/
theorem mac_frame (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).row = s.row ∧ (next s i).got_a = s.got_a ∧ (next s i).got_w = s.got_w ∧ (next s i).ti = s.ti ∧
    (next s i).tj = s.tj ∧ (next s i).a_buf0 = s.a_buf0 ∧ (next s i).a_buf1 = s.a_buf1 ∧
    (next s i).a_buf2 = s.a_buf2 ∧ (next s i).a_buf3 = s.a_buf3 ∧ (next s i).b_buf0 = s.b_buf0 ∧
    (next s i).b_buf1 = s.b_buf1 ∧ (next s i).b_buf2 = s.b_buf2 ∧ (next s i).b_buf3 = s.b_buf3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> circ
theorem mac_tl (s : State) (i : Inputs) (h : s.state = 2#3) : (next s i).tl = s.tl + 1#1 := by circ
theorem mac_state (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).state = (if s.tl = 1#1 then 3#3 else 0#3) := by circ
theorem mac_acc_0_0 (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).acc.extractLsb' 0 11 =
    (if s.tl = 0#1 then 0#11 else s.acc.extractLsb' 0 11) +
      ((s.a_buf0).extractLsb' 0 4).signExtend 11 * ((s.b_buf0).extractLsb' 0 4).signExtend 11 +
      ((s.a_buf0).extractLsb' 4 4).signExtend 11 * ((s.b_buf1).extractLsb' 0 4).signExtend 11 +
      ((s.a_buf0).extractLsb' 8 4).signExtend 11 * ((s.b_buf2).extractLsb' 0 4).signExtend 11 +
      ((s.a_buf0).extractLsb' 12 4).signExtend 11 * ((s.b_buf3).extractLsb' 0 4).signExtend 11 := by circ
theorem mac_acc_0_1 (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).acc.extractLsb' 11 11 =
    (if s.tl = 0#1 then 0#11 else s.acc.extractLsb' 11 11) +
      ((s.a_buf0).extractLsb' 0 4).signExtend 11 * ((s.b_buf0).extractLsb' 4 4).signExtend 11 +
      ((s.a_buf0).extractLsb' 4 4).signExtend 11 * ((s.b_buf1).extractLsb' 4 4).signExtend 11 +
      ((s.a_buf0).extractLsb' 8 4).signExtend 11 * ((s.b_buf2).extractLsb' 4 4).signExtend 11 +
      ((s.a_buf0).extractLsb' 12 4).signExtend 11 * ((s.b_buf3).extractLsb' 4 4).signExtend 11 := by circ
theorem mac_acc_0_2 (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).acc.extractLsb' 22 11 =
    (if s.tl = 0#1 then 0#11 else s.acc.extractLsb' 22 11) +
      ((s.a_buf0).extractLsb' 0 4).signExtend 11 * ((s.b_buf0).extractLsb' 8 4).signExtend 11 +
      ((s.a_buf0).extractLsb' 4 4).signExtend 11 * ((s.b_buf1).extractLsb' 8 4).signExtend 11 +
      ((s.a_buf0).extractLsb' 8 4).signExtend 11 * ((s.b_buf2).extractLsb' 8 4).signExtend 11 +
      ((s.a_buf0).extractLsb' 12 4).signExtend 11 * ((s.b_buf3).extractLsb' 8 4).signExtend 11 := by circ
theorem mac_acc_0_3 (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).acc.extractLsb' 33 11 =
    (if s.tl = 0#1 then 0#11 else s.acc.extractLsb' 33 11) +
      ((s.a_buf0).extractLsb' 0 4).signExtend 11 * ((s.b_buf0).extractLsb' 12 4).signExtend 11 +
      ((s.a_buf0).extractLsb' 4 4).signExtend 11 * ((s.b_buf1).extractLsb' 12 4).signExtend 11 +
      ((s.a_buf0).extractLsb' 8 4).signExtend 11 * ((s.b_buf2).extractLsb' 12 4).signExtend 11 +
      ((s.a_buf0).extractLsb' 12 4).signExtend 11 * ((s.b_buf3).extractLsb' 12 4).signExtend 11 := by circ
theorem mac_acc_1_0 (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).acc.extractLsb' 44 11 =
    (if s.tl = 0#1 then 0#11 else s.acc.extractLsb' 44 11) +
      ((s.a_buf1).extractLsb' 0 4).signExtend 11 * ((s.b_buf0).extractLsb' 0 4).signExtend 11 +
      ((s.a_buf1).extractLsb' 4 4).signExtend 11 * ((s.b_buf1).extractLsb' 0 4).signExtend 11 +
      ((s.a_buf1).extractLsb' 8 4).signExtend 11 * ((s.b_buf2).extractLsb' 0 4).signExtend 11 +
      ((s.a_buf1).extractLsb' 12 4).signExtend 11 * ((s.b_buf3).extractLsb' 0 4).signExtend 11 := by circ
theorem mac_acc_1_1 (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).acc.extractLsb' 55 11 =
    (if s.tl = 0#1 then 0#11 else s.acc.extractLsb' 55 11) +
      ((s.a_buf1).extractLsb' 0 4).signExtend 11 * ((s.b_buf0).extractLsb' 4 4).signExtend 11 +
      ((s.a_buf1).extractLsb' 4 4).signExtend 11 * ((s.b_buf1).extractLsb' 4 4).signExtend 11 +
      ((s.a_buf1).extractLsb' 8 4).signExtend 11 * ((s.b_buf2).extractLsb' 4 4).signExtend 11 +
      ((s.a_buf1).extractLsb' 12 4).signExtend 11 * ((s.b_buf3).extractLsb' 4 4).signExtend 11 := by circ
theorem mac_acc_1_2 (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).acc.extractLsb' 66 11 =
    (if s.tl = 0#1 then 0#11 else s.acc.extractLsb' 66 11) +
      ((s.a_buf1).extractLsb' 0 4).signExtend 11 * ((s.b_buf0).extractLsb' 8 4).signExtend 11 +
      ((s.a_buf1).extractLsb' 4 4).signExtend 11 * ((s.b_buf1).extractLsb' 8 4).signExtend 11 +
      ((s.a_buf1).extractLsb' 8 4).signExtend 11 * ((s.b_buf2).extractLsb' 8 4).signExtend 11 +
      ((s.a_buf1).extractLsb' 12 4).signExtend 11 * ((s.b_buf3).extractLsb' 8 4).signExtend 11 := by circ
theorem mac_acc_1_3 (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).acc.extractLsb' 77 11 =
    (if s.tl = 0#1 then 0#11 else s.acc.extractLsb' 77 11) +
      ((s.a_buf1).extractLsb' 0 4).signExtend 11 * ((s.b_buf0).extractLsb' 12 4).signExtend 11 +
      ((s.a_buf1).extractLsb' 4 4).signExtend 11 * ((s.b_buf1).extractLsb' 12 4).signExtend 11 +
      ((s.a_buf1).extractLsb' 8 4).signExtend 11 * ((s.b_buf2).extractLsb' 12 4).signExtend 11 +
      ((s.a_buf1).extractLsb' 12 4).signExtend 11 * ((s.b_buf3).extractLsb' 12 4).signExtend 11 := by circ
theorem mac_acc_2_0 (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).acc.extractLsb' 88 11 =
    (if s.tl = 0#1 then 0#11 else s.acc.extractLsb' 88 11) +
      ((s.a_buf2).extractLsb' 0 4).signExtend 11 * ((s.b_buf0).extractLsb' 0 4).signExtend 11 +
      ((s.a_buf2).extractLsb' 4 4).signExtend 11 * ((s.b_buf1).extractLsb' 0 4).signExtend 11 +
      ((s.a_buf2).extractLsb' 8 4).signExtend 11 * ((s.b_buf2).extractLsb' 0 4).signExtend 11 +
      ((s.a_buf2).extractLsb' 12 4).signExtend 11 * ((s.b_buf3).extractLsb' 0 4).signExtend 11 := by circ
theorem mac_acc_2_1 (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).acc.extractLsb' 99 11 =
    (if s.tl = 0#1 then 0#11 else s.acc.extractLsb' 99 11) +
      ((s.a_buf2).extractLsb' 0 4).signExtend 11 * ((s.b_buf0).extractLsb' 4 4).signExtend 11 +
      ((s.a_buf2).extractLsb' 4 4).signExtend 11 * ((s.b_buf1).extractLsb' 4 4).signExtend 11 +
      ((s.a_buf2).extractLsb' 8 4).signExtend 11 * ((s.b_buf2).extractLsb' 4 4).signExtend 11 +
      ((s.a_buf2).extractLsb' 12 4).signExtend 11 * ((s.b_buf3).extractLsb' 4 4).signExtend 11 := by circ
theorem mac_acc_2_2 (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).acc.extractLsb' 110 11 =
    (if s.tl = 0#1 then 0#11 else s.acc.extractLsb' 110 11) +
      ((s.a_buf2).extractLsb' 0 4).signExtend 11 * ((s.b_buf0).extractLsb' 8 4).signExtend 11 +
      ((s.a_buf2).extractLsb' 4 4).signExtend 11 * ((s.b_buf1).extractLsb' 8 4).signExtend 11 +
      ((s.a_buf2).extractLsb' 8 4).signExtend 11 * ((s.b_buf2).extractLsb' 8 4).signExtend 11 +
      ((s.a_buf2).extractLsb' 12 4).signExtend 11 * ((s.b_buf3).extractLsb' 8 4).signExtend 11 := by circ
theorem mac_acc_2_3 (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).acc.extractLsb' 121 11 =
    (if s.tl = 0#1 then 0#11 else s.acc.extractLsb' 121 11) +
      ((s.a_buf2).extractLsb' 0 4).signExtend 11 * ((s.b_buf0).extractLsb' 12 4).signExtend 11 +
      ((s.a_buf2).extractLsb' 4 4).signExtend 11 * ((s.b_buf1).extractLsb' 12 4).signExtend 11 +
      ((s.a_buf2).extractLsb' 8 4).signExtend 11 * ((s.b_buf2).extractLsb' 12 4).signExtend 11 +
      ((s.a_buf2).extractLsb' 12 4).signExtend 11 * ((s.b_buf3).extractLsb' 12 4).signExtend 11 := by circ
theorem mac_acc_3_0 (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).acc.extractLsb' 132 11 =
    (if s.tl = 0#1 then 0#11 else s.acc.extractLsb' 132 11) +
      ((s.a_buf3).extractLsb' 0 4).signExtend 11 * ((s.b_buf0).extractLsb' 0 4).signExtend 11 +
      ((s.a_buf3).extractLsb' 4 4).signExtend 11 * ((s.b_buf1).extractLsb' 0 4).signExtend 11 +
      ((s.a_buf3).extractLsb' 8 4).signExtend 11 * ((s.b_buf2).extractLsb' 0 4).signExtend 11 +
      ((s.a_buf3).extractLsb' 12 4).signExtend 11 * ((s.b_buf3).extractLsb' 0 4).signExtend 11 := by circ
theorem mac_acc_3_1 (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).acc.extractLsb' 143 11 =
    (if s.tl = 0#1 then 0#11 else s.acc.extractLsb' 143 11) +
      ((s.a_buf3).extractLsb' 0 4).signExtend 11 * ((s.b_buf0).extractLsb' 4 4).signExtend 11 +
      ((s.a_buf3).extractLsb' 4 4).signExtend 11 * ((s.b_buf1).extractLsb' 4 4).signExtend 11 +
      ((s.a_buf3).extractLsb' 8 4).signExtend 11 * ((s.b_buf2).extractLsb' 4 4).signExtend 11 +
      ((s.a_buf3).extractLsb' 12 4).signExtend 11 * ((s.b_buf3).extractLsb' 4 4).signExtend 11 := by circ
theorem mac_acc_3_2 (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).acc.extractLsb' 154 11 =
    (if s.tl = 0#1 then 0#11 else s.acc.extractLsb' 154 11) +
      ((s.a_buf3).extractLsb' 0 4).signExtend 11 * ((s.b_buf0).extractLsb' 8 4).signExtend 11 +
      ((s.a_buf3).extractLsb' 4 4).signExtend 11 * ((s.b_buf1).extractLsb' 8 4).signExtend 11 +
      ((s.a_buf3).extractLsb' 8 4).signExtend 11 * ((s.b_buf2).extractLsb' 8 4).signExtend 11 +
      ((s.a_buf3).extractLsb' 12 4).signExtend 11 * ((s.b_buf3).extractLsb' 8 4).signExtend 11 := by circ
theorem mac_acc_3_3 (s : State) (i : Inputs) (h : s.state = 2#3) :
    (next s i).acc.extractLsb' 165 11 =
    (if s.tl = 0#1 then 0#11 else s.acc.extractLsb' 165 11) +
      ((s.a_buf3).extractLsb' 0 4).signExtend 11 * ((s.b_buf0).extractLsb' 12 4).signExtend 11 +
      ((s.a_buf3).extractLsb' 4 4).signExtend 11 * ((s.b_buf1).extractLsb' 12 4).signExtend 11 +
      ((s.a_buf3).extractLsb' 8 4).signExtend 11 * ((s.b_buf2).extractLsb' 12 4).signExtend 11 +
      ((s.a_buf3).extractLsb' 12 4).signExtend 11 * ((s.b_buf3).extractLsb' 12 4).signExtend 11 := by circ

/-! ## WRITE (state 3): offer row `row` of the tile; on wr_ready go to the next row, tile, or done -/
theorem write_frame (s : State) (i : Inputs) (h : s.state = 3#3) :
    (next s i).acc = s.acc ∧ (next s i).tl = s.tl ∧ (next s i).got_a = s.got_a ∧ (next s i).got_w = s.got_w := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> circ
theorem write_row (s : State) (i : Inputs) (h : s.state = 3#3) :
    (next s i).row = (if i.wr_ready = 1#1 then s.row + 1#2 else s.row) := by circ
theorem write_tj (s : State) (i : Inputs) (h : s.state = 3#3) :
    (next s i).tj = (if i.wr_ready = 1#1 ∧ s.row = 3#2 then s.tj + 1#1 else s.tj) := by circ
theorem write_ti (s : State) (i : Inputs) (h : s.state = 3#3) :
    (next s i).ti = (if i.wr_ready = 1#1 ∧ s.row = 3#2 ∧ s.tj = 1#1 ∧ s.ti = 0#1 then 1#1 else s.ti) := by circ
theorem write_state (s : State) (i : Inputs) (h : s.state = 3#3) : (next s i).state =
    (if i.wr_ready = 1#1 ∧ s.row = 3#2 ∧ s.tj = 1#1 ∧ s.ti = 1#1 then 4#3
     else if i.wr_ready = 1#1 ∧ s.row = 3#2 then 0#3 else 3#3) := by circ

/-! ## DONE (state 4) -/
theorem done_state (s : State) (i : Inputs) (h : s.state = 4#3) : (next s i).state = 4#3 := by circ

/-! ## The copies (every state) -/
/-- Every register equals its copy. -/
structure Good (s : State) : Prop where
  state : s.state = s.state_c
  ti : s.ti = s.ti_c
  tj : s.tj = s.tj_c
  tl : s.tl = s.tl_c
  row : s.row = s.row_c
  got_a : s.got_a = s.got_a_c
  got_w : s.got_w = s.got_w_c
  a_buf0 : s.a_buf0 = s.a_buf0_c
  a_buf1 : s.a_buf1 = s.a_buf1_c
  a_buf2 : s.a_buf2 = s.a_buf2_c
  a_buf3 : s.a_buf3 = s.a_buf3_c
  b_buf0 : s.b_buf0 = s.b_buf0_c
  b_buf1 : s.b_buf1 = s.b_buf1_c
  b_buf2 : s.b_buf2 = s.b_buf2_c
  b_buf3 : s.b_buf3 = s.b_buf3_c
  acc : s.acc = s.acc_c

theorem good_init : Good init := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After any step, from any state: a register and its copy have loaded the same value. -/
theorem good_next (s : State) (i : Inputs) : Good (next s i) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `err` is low exactly when every register equals its copy. -/
theorem no_err_of_good (s : State) (i : Inputs) (h : Good s) : (out s i).err = 0#1 := by
  cases h; circ
theorem good_of_no_err (s : State) (i : Inputs) (h : (out s i).err = 0#1) : Good s := by
  simp only [GoldenCircuit.out, cmpNe_uu, bitOr] at h
  constructor <;> bv_decide

end AccelCircuit

