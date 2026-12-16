import Spec
import AccelCircuit
open SpireSemantics Interface AccelTask GoldenCircuit AccelCircuit

/-! # The golden `accel_core` meets the task-level contract (AccelTask.TaskCorrect)

Proof by an invariant over the world (design state, outstanding requests, output memory), one clause per state of
the golden's controller. The circuit facts it uses are in AccelCircuit (each closed by `bv_decide` on the translated
circuit); this file contains only word-level reasoning. -/
namespace AccelProof

/-! ## Arithmetic: the PE's products and sums in the 11-bit ring -/

def term (X W : Mat) (i l j : Nat) : BitVec 11 := (X i l).signExtend 11 * (W l j).signExtend 11

def bsum : Nat → (Nat → BitVec 11) → BitVec 11
  | 0, _ => 0
  | k + 1, f => bsum k f + f k

theorem ofInt_isum (k : Nat) (f : Nat → Int) : BitVec.ofInt 11 (isum k f) = bsum k (fun l => BitVec.ofInt 11 (f l)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [isum, bsum, BitVec.ofInt_add, ih]

theorem yElem_eq (X W : Mat) (i j : Nat) : yElem X W i j = bsum 8 (fun l => term X W i l j) := by
  simp only [yElem, ofInt_isum, BitVec.ofInt_mul, term, BitVec.signExtend]

theorem bsum_add4 (m : Nat) (f : Nat → BitVec 11) :
    bsum (m + 4) f = bsum m f + (f m + f (m + 1) + f (m + 2) + f (m + 3)) := by
  simp only [bsum, BitVec.add_assoc]

/-! ## Bits -/

theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by bv_decide

theorem addr_toNat (a : BitVec 1) (b : BitVec 2) (c : BitVec 1) :
    (a ++ b ++ c).toNat = 8 * a.toNat + 2 * b.toNat + c.toNat := by
  rw [BitVec.toNat_append, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt,
      ← Nat.shiftLeft_add_eq_or_of_lt c.isLt, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

theorem el0 (e3 e2 e1 e0 : BitVec 4) : (e3 ++ e2 ++ e1 ++ e0).extractLsb' 0 4 = e0 := by bv_decide
theorem el1 (e3 e2 e1 e0 : BitVec 4) : (e3 ++ e2 ++ e1 ++ e0).extractLsb' 4 4 = e1 := by bv_decide
theorem el2 (e3 e2 e1 e0 : BitVec 4) : (e3 ++ e2 ++ e1 ++ e0).extractLsb' 8 4 = e2 := by bv_decide
theorem el3 (e3 e2 e1 e0 : BitVec 4) : (e3 ++ e2 ++ e1 ++ e0).extractLsb' 12 4 = e3 := by bv_decide

theorem row0 (acc : BitVec 176) : acc.extractLsb' 0 44 =
    acc.extractLsb' 33 11 ++ acc.extractLsb' 22 11 ++ acc.extractLsb' 11 11 ++ acc.extractLsb' 0 11 := by bv_decide
theorem row1 (acc : BitVec 176) : acc.extractLsb' 44 44 =
    acc.extractLsb' 77 11 ++ acc.extractLsb' 66 11 ++ acc.extractLsb' 55 11 ++ acc.extractLsb' 44 11 := by bv_decide
theorem row2 (acc : BitVec 176) : acc.extractLsb' 88 44 =
    acc.extractLsb' 121 11 ++ acc.extractLsb' 110 11 ++ acc.extractLsb' 99 11 ++ acc.extractLsb' 88 11 := by bv_decide
theorem row3 (acc : BitVec 176) : acc.extractLsb' 132 44 =
    acc.extractLsb' 165 11 ++ acc.extractLsb' 154 11 ++ acc.extractLsb' 143 11 ++ acc.extractLsb' 132 11 := by
  bv_decide


theorem ofBool_one (b : Bool) : (BitVec.ofBool b = 1#1) ↔ b = true := by cases b <;> decide

/-! ## The invariant -/

def abuf (s : State) : Nat → BitVec 16
  | 0 => s.a_buf0 | 1 => s.a_buf1 | 2 => s.a_buf2 | _ => s.a_buf3
def bbuf (s : State) : Nat → BitVec 16
  | 0 => s.b_buf0 | 1 => s.b_buf1 | 2 => s.b_buf2 | _ => s.b_buf3

/-- X address of tile row `k` of the current A tile, and W address of row `k` of the current B tile. -/
def xa (s : State) (k : Nat) : Nat := 8 * s.ti.toNat + 2 * k + s.tl.toNat
def wa (s : State) (k : Nat) : Nat := 8 * s.tl.toNat + 2 * k + s.tj.toNat

def BufA (X : Mat) (s : State) (k : Nat) : Prop := abuf s k = xWord X (xa s k)
def BufB (W : Mat) (s : State) (k : Nat) : Prop := bbuf s k = wWord W (wa s k)

def accEl (s : State) (i j : Nat) : BitVec 11 := s.acc.extractLsb' (11 * (4 * i + j)) 11

/-- Every element of the accumulator tile holds the first `m` terms of its output element. -/
def AccOK (X W : Mat) (s : State) (m : Nat) : Prop :=
  ∀ i j, i < 4 → j < 4 → accEl s i j = bsum m (fun l => term X W (4 * s.ti.toNat + i) l (4 * s.tj.toNat + j))

/-- Output tile of a Y word address, in the order the golden writes tiles. -/
def tile (a : Nat) : Nat := 2 * (a / 8) + a % 2
def cur (s : State) : Nat := 2 * s.ti.toNat + s.tj.toNat

def YOK (X W : Mat) (y : Nat → Option (BitVec 44)) (P : Nat → Prop) : Prop :=
  ∀ a, a < 16 → P a → y a = some (yWord X W a)

def Inv (X W : Mat) (w : World State) : Prop :=
  (w.s.state = 0#3 ∧ w.qa = [] ∧ w.qw = [] ∧ w.s.got_a = 0#1 ∧ w.s.got_w = 0#1 ∧
    (∀ k, k < w.s.row.toNat → BufA X w.s k ∧ BufB W w.s k) ∧ (w.s.tl = 1#1 → AccOK X W w.s 4) ∧
    YOK X W w.y (fun a => tile a < cur w.s)) ∨
  (w.s.state = 1#3 ∧ w.qa = (if w.s.got_a = 1#1 then [] else [xa w.s w.s.row.toNat]) ∧
    w.qw = (if w.s.got_w = 1#1 then [] else [wa w.s w.s.row.toNat]) ∧
    (w.s.got_a = 1#1 → BufA X w.s w.s.row.toNat) ∧ (w.s.got_w = 1#1 → BufB W w.s w.s.row.toNat) ∧
    (∀ k, k < w.s.row.toNat → BufA X w.s k ∧ BufB W w.s k) ∧ (w.s.tl = 1#1 → AccOK X W w.s 4) ∧
    YOK X W w.y (fun a => tile a < cur w.s)) ∨
  (w.s.state = 2#3 ∧ w.qa = [] ∧ w.qw = [] ∧ w.s.got_a = 0#1 ∧ w.s.got_w = 0#1 ∧ w.s.row = 0#2 ∧
    (∀ k, k < 4 → BufA X w.s k ∧ BufB W w.s k) ∧ (w.s.tl = 1#1 → AccOK X W w.s 4) ∧
    YOK X W w.y (fun a => tile a < cur w.s)) ∨
  (w.s.state = 3#3 ∧ w.qa = [] ∧ w.qw = [] ∧ w.s.got_a = 0#1 ∧ w.s.got_w = 0#1 ∧ w.s.tl = 0#1 ∧
    AccOK X W w.s 8 ∧ YOK X W w.y (fun a => tile a < cur w.s ∨ (tile a = cur w.s ∧ a / 2 % 4 < w.s.row.toNat))) ∨
  (w.s.state = 4#3 ∧ YOK X W w.y (fun _ => True))

abbrev M := GoldenCircuit.machine

theorem inv_init (X W : Mat) (env : Nat → Choice) : Inv X W (run M X W env 0) := by
  refine Or.inl ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro k hk; simp [run, M, GoldenCircuit.machine, GoldenCircuit.init] at hk
  · intro h; simp [run, M, GoldenCircuit.machine, GoldenCircuit.init] at h
  · intro a _ h; simp [run, M, GoldenCircuit.machine, GoldenCircuit.init, cur] at h

/-- The world after one step, field by field (definitional). -/
theorem step_s (X W : Mat) (w : World State) (c : Choice) : (step M X W w c).s = next w.s (inputs X W w c) := rfl
theorem step_qa (X W : Mat) (w : World State) (c : Choice) : (step M X W w c).qa =
    (if deliver c.da w.qa then w.qa.tail else w.qa) ++
    (if (out w.s (inputs X W w c)).rda_req = 1#1 then [(out w.s (inputs X W w c)).rda_addr.toNat] else []) := rfl
theorem step_qw (X W : Mat) (w : World State) (c : Choice) : (step M X W w c).qw =
    (if deliver c.dw w.qw then w.qw.tail else w.qw) ++
    (if (out w.s (inputs X W w c)).rdw_req = 1#1 then [(out w.s (inputs X W w c)).rdw_addr.toNat] else []) := rfl
theorem step_y (X W : Mat) (w : World State) (c : Choice) (a : Nat) : (step M X W w c).y a =
    (if (out w.s (inputs X W w c)).wr_valid = 1#1 ∧ c.rdy = true ∧ a = (out w.s (inputs X W w c)).wr_addr.toNat
     then some (out w.s (inputs X W w c)).wr_data else w.y a) := rfl

/-- In a state that neither requests nor writes, the queues lose only answered heads and the memory is unchanged. -/
theorem quiet (X W : Mat) (w : World State) (c : Choice) (h0 : w.s.state ≠ 0#3) (h3 : w.s.state ≠ 3#3) :
    (step M X W w c).qa = (if deliver c.da w.qa then w.qa.tail else w.qa) ∧
    (step M X W w c).qw = (if deliver c.dw w.qw then w.qw.tail else w.qw) ∧ (step M X W w c).y = w.y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [step_qa, out_rda_req]; simp [h0]
  · rw [step_qw, out_rdw_req]; simp [h0]
  · funext a; rw [step_y, out_wr_valid]; simp [h3]

theorem inv_done (X W : Mat) (w : World State) (c : Choice) (hs : w.s.state = 4#3)
    (hy : YOK X W w.y (fun _ => True)) : Inv X W (step M X W w c) := by
  obtain ⟨-, -, hy'⟩ := quiet X W w c (by rw [hs]; decide) (by rw [hs]; decide)
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)))
  · rw [step_s]; exact done_state _ _ hs
  · rw [hy']; exact hy

theorem inv_issue (X W : Mat) (w : World State) (c : Choice) (hs : w.s.state = 0#3) (hqa : w.qa = [])
    (hqw : w.qw = []) (hga : w.s.got_a = 0#1) (hgw : w.s.got_w = 0#1)
    (hb : ∀ k, k < w.s.row.toNat → BufA X w.s k ∧ BufB W w.s k) (hacc : w.s.tl = 1#1 → AccOK X W w.s 4)
    (hy : YOK X W w.y (fun a => tile a < cur w.s)) : Inv X W (step M X W w c) := by
  have hn := issue_next w.s (inputs X W w c) hs
  have hsq : (step M X W w c).s = issueState w.s := by rw [step_s, hn]
  refine Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;> rw [hsq]
  · rw [step_qa, out_rda_req, out_rda_addr, hqa]; simp [hs, hga, deliver, xa]; simpa [BitVec.toNat_append] using addr_toNat w.s.ti w.s.row w.s.tl
  · rw [step_qw, out_rdw_req, out_rdw_addr, hqw]; simp [hs, hgw, deliver, wa]; simpa [BitVec.toNat_append] using addr_toNat w.s.tl w.s.row w.s.tj
  · simp [issueState, hga]
  · simp [issueState, hgw]
  · exact hb
  · exact hacc
  · have : (step M X W w c).y = w.y := by
      funext a; rw [step_y, out_wr_valid]; simp [hs]
    rw [this]; exact hy


/-! ## Congruences: what the invariant reads from the state -/

theorem xa_congr {s s' : State} (hi : s'.ti = s.ti) (hl : s'.tl = s.tl) (k : Nat) : xa s' k = xa s k := by
  simp [xa, hi, hl]
theorem wa_congr {s s' : State} (hl : s'.tl = s.tl) (hj : s'.tj = s.tj) (k : Nat) : wa s' k = wa s k := by
  simp [wa, hj, hl]
theorem cur_congr {s s' : State} (hi : s'.ti = s.ti) (hj : s'.tj = s.tj) : cur s' = cur s := by simp [cur, hi, hj]
theorem accOK_congr (X W : Mat) {s s' : State} (ha : s'.acc = s.acc) (hi : s'.ti = s.ti) (hj : s'.tj = s.tj)
    (m : Nat) : AccOK X W s' m ↔ AccOK X W s m := by simp [AccOK, accEl, ha, hi, hj]

theorem row_eq_iff (r : BitVec 2) (k : Nat) (hk : k < 4) : r = BitVec.ofNat 2 k ↔ r.toNat = k := by
  rw [BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ## WAIT -/

theorem wait_abuf (s : State) (i : Inputs) (h : s.state = 1#3) (k : Nat) (hk : k < 4) :
    abuf (next s i) k = (if i.rda_valid = 1#1 ∧ s.row.toNat = k then i.rda_data else abuf s k) := by
  match k, hk with
  | 0, _ => simp only [abuf]; rw [wait_a_buf0 s i h]; simp only [row_eq_iff s.row 0 (by omega)]
  | 1, _ => simp only [abuf]; rw [wait_a_buf1 s i h]; simp only [row_eq_iff s.row 1 (by omega)]
  | 2, _ => simp only [abuf]; rw [wait_a_buf2 s i h]; simp only [row_eq_iff s.row 2 (by omega)]
  | 3, _ => simp only [abuf]; rw [wait_a_buf3 s i h]; simp only [row_eq_iff s.row 3 (by omega)]

theorem wait_bbuf (s : State) (i : Inputs) (h : s.state = 1#3) (k : Nat) (hk : k < 4) :
    bbuf (next s i) k = (if i.rdw_valid = 1#1 ∧ s.row.toNat = k then i.rdw_data else bbuf s k) := by
  match k, hk with
  | 0, _ => simp only [bbuf]; rw [wait_b_buf0 s i h]; simp only [row_eq_iff s.row 0 (by omega)]
  | 1, _ => simp only [bbuf]; rw [wait_b_buf1 s i h]; simp only [row_eq_iff s.row 1 (by omega)]
  | 2, _ => simp only [bbuf]; rw [wait_b_buf2 s i h]; simp only [row_eq_iff s.row 2 (by omega)]
  | 3, _ => simp only [bbuf]; rw [wait_b_buf3 s i h]; simp only [row_eq_iff s.row 3 (by omega)]

/-- A response arrives only for an outstanding request; in WAIT that is the current row's. -/
theorem wait_arrive_a (X : Mat) (w : World State) (c : Choice)
    (hqa : w.qa = (if w.s.got_a = 1#1 then [] else [xa w.s w.s.row.toNat])) (hd : deliver c.da w.qa = true) :
    w.s.got_a = 0#1 ∧ w.qa = [xa w.s w.s.row.toNat] := by
  rcases bv1_cases w.s.got_a with h | h
  · exact ⟨h, by simp [hqa, h]⟩
  · simp [hqa, h, deliver] at hd
theorem wait_arrive_w (W : Mat) (w : World State) (c : Choice)
    (hqw : w.qw = (if w.s.got_w = 1#1 then [] else [wa w.s w.s.row.toNat])) (hd : deliver c.dw w.qw = true) :
    w.s.got_w = 0#1 ∧ w.qw = [wa w.s w.s.row.toNat] := by
  rcases bv1_cases w.s.got_w with h | h
  · exact ⟨h, by simp [hqw, h]⟩
  · simp [hqw, h, deliver] at hd

theorem inv_wait (X W : Mat) (w : World State) (c : Choice) (hs : w.s.state = 1#3)
    (hqa : w.qa = (if w.s.got_a = 1#1 then [] else [xa w.s w.s.row.toNat]))
    (hqw : w.qw = (if w.s.got_w = 1#1 then [] else [wa w.s w.s.row.toNat]))
    (hfa : w.s.got_a = 1#1 → BufA X w.s w.s.row.toNat) (hfw : w.s.got_w = 1#1 → BufB W w.s w.s.row.toNat)
    (hb : ∀ k, k < w.s.row.toNat → BufA X w.s k ∧ BufB W w.s k) (hacc : w.s.tl = 1#1 → AccOK X W w.s 4)
    (hy : YOK X W w.y (fun a => tile a < cur w.s)) : Inv X W (step M X W w c) := by
  have hr4 : w.s.row.toNat < 4 := w.s.row.isLt
  obtain ⟨hqa', hqw', hy'⟩ := quiet X W w c (by rw [hs]; decide) (by rw [hs]; decide)
  obtain ⟨hti, htj, htl, hac⟩ := wait_frame w.s (inputs X W w c) hs
  rw [← step_s] at hti htj htl hac
  have hva : (inputs X W w c).rda_valid = 1#1 ↔ deliver c.da w.qa = true := ofBool_one _
  have hvw : (inputs X W w c).rdw_valid = 1#1 ↔ deliver c.dw w.qw = true := ofBool_one _
  -- the row buffers after the edge
  have hA : ∀ k, k < 4 → (BufA X (step M X W w c).s k ↔
      if deliver c.da w.qa = true ∧ w.s.row.toNat = k then True else BufA X w.s k) := by
    intro k hk
    simp only [BufA]; rw [xa_congr hti htl]; simp only [step_s, wait_abuf _ _ hs k hk, hva]
    by_cases hd : deliver c.da w.qa = true
    · obtain ⟨-, hq⟩ := wait_arrive_a X w c hqa hd
      have hda : c.da = true := by simpa [deliver, hq] using hd
      by_cases hk' : w.s.row.toNat = k
      · subst hk'; simp [hd, inputs, deliver, hq, hda, xa]
      · simp [hd, hk']
    · simp [hd]
  have hB : ∀ k, k < 4 → (BufB W (step M X W w c).s k ↔
      if deliver c.dw w.qw = true ∧ w.s.row.toNat = k then True else BufB W w.s k) := by
    intro k hk
    simp only [BufB]; rw [wa_congr htl htj]; simp only [step_s, wait_bbuf _ _ hs k hk, hvw]
    by_cases hd : deliver c.dw w.qw = true
    · obtain ⟨-, hq⟩ := wait_arrive_w W w c hqw hd
      have hdw : c.dw = true := by simpa [deliver, hq] using hd
      by_cases hk' : w.s.row.toNat = k
      · subst hk'; simp [hd, inputs, deliver, hq, hdw, wa]
      · simp [hd, hk']
    · simp [hd]
  have hold : ∀ k, k < w.s.row.toNat → BufA X (step M X W w c).s k ∧ BufB W (step M X W w c).s k := by
    intro k hk
    rw [hA k (by omega), hB k (by omega)]
    have : ¬ w.s.row.toNat = k := by omega
    simp [this, hb k hk]
  have hcurA : (w.s.got_a = 1#1 ∨ deliver c.da w.qa = true) → BufA X (step M X W w c).s w.s.row.toNat := by
    intro h; rw [hA _ hr4]
    by_cases hd : deliver c.da w.qa = true
    · simp [hd]
    · simp [hd]; exact hfa (by simpa [hd] using h)
  have hcurB : (w.s.got_w = 1#1 ∨ deliver c.dw w.qw = true) → BufB W (step M X W w c).s w.s.row.toNat := by
    intro h; rw [hB _ hr4]
    by_cases hd : deliver c.dw w.qw = true
    · simp [hd]
    · simp [hd]; exact hfw (by simpa [hd] using h)
  have hacc' : (step M X W w c).s.tl = 1#1 → AccOK X W (step M X W w c).s 4 := by
    rw [accOK_congr X W hac hti htj, htl]; exact hacc
  have hycur : YOK X W (step M X W w c).y (fun a => tile a < cur (step M X W w c).s) := by
    rw [hy', cur_congr hti htj]; exact hy
  have hga := wait_got_a w.s (inputs X W w c) hs
  have hgw := wait_got_w w.s (inputs X W w c) hs
  have hrow := wait_row w.s (inputs X W w c) hs
  have hst := wait_state w.s (inputs X W w c) hs
  rw [← step_s] at hga hgw hrow hst
  simp only [hva, hvw] at hga hgw hrow hst
  by_cases hboth : (w.s.got_a = 1#1 ∨ deliver c.da w.qa = true) ∧ (w.s.got_w = 1#1 ∨ deliver c.dw w.qw = true)
  · -- both rows are in: the queues are empty again
    rw [if_pos hboth] at hga hgw hrow hst
    have hqa0 : (step M X W w c).qa = [] := by
      rw [hqa']
      by_cases hd : deliver c.da w.qa = true
      · rw [if_pos hd, (wait_arrive_a X w c hqa hd).2]; rfl
      · have : w.s.got_a = 1#1 := by simpa [hd] using hboth.1
        simp [hd, hqa, this]
    have hqw0 : (step M X W w c).qw = [] := by
      rw [hqw']
      by_cases hd : deliver c.dw w.qw = true
      · rw [if_pos hd, (wait_arrive_w W w c hqw hd).2]; rfl
      · have : w.s.got_w = 1#1 := by simpa [hd] using hboth.2
        simp [hd, hqw, this]
    by_cases h3 : w.s.row = 3#2
    · -- last row: go to MAC with row 0 and all four rows buffered
      rw [if_pos h3] at hst
      have hr0 : (step M X W w c).s.row = 0#2 := by rw [hrow, h3]; decide
      have h3n : w.s.row.toNat = 3 := by rw [h3]; decide
      refine Or.inr (Or.inr (Or.inl ⟨hst, hqa0, hqw0, hga, hgw, hr0, ?_, hacc', hycur⟩))
      intro k hk
      by_cases hk3 : k = 3
      · subst hk3; rw [← h3n]; exact ⟨hcurA hboth.1, hcurB hboth.2⟩
      · exact hold k (by omega)
    · -- next row: ISSUE with row + 1
      rw [if_neg h3] at hst
      have hrn : (step M X W w c).s.row.toNat = w.s.row.toNat + 1 := by
        rw [hrow]; have : w.s.row.toNat ≠ 3 := fun e => h3 (by rw [BitVec.toNat_eq]; simpa using e)
        rw [BitVec.toNat_add]; simp; omega
      refine Or.inl ⟨hst, hqa0, hqw0, hga, hgw, ?_, hacc', hycur⟩
      intro k hk
      rw [hrn] at hk
      by_cases hkr : k = w.s.row.toNat
      · subst hkr; exact ⟨hcurA hboth.1, hcurB hboth.2⟩
      · exact hold k (by omega)
  · -- still waiting
    rw [if_neg hboth] at hga hgw hrow hst
    have hrr : (step M X W w c).s.row.toNat = w.s.row.toNat := by rw [hrow]
    refine Or.inr (Or.inl ⟨hst, ?_, ?_, ?_, ?_, ?_, hacc', hycur⟩)
    · rw [hqa', hrr, xa_congr hti htl]
      by_cases hd : deliver c.da w.qa = true
      · have : (step M X W w c).s.got_a = 1#1 := by rw [hga, if_pos hd]
        rw [if_pos hd, (wait_arrive_a X w c hqa hd).2, this, if_pos rfl]; rfl
      · have : (step M X W w c).s.got_a = w.s.got_a := by rw [hga, if_neg hd]
        rw [if_neg hd, this, ← hqa]
    · rw [hqw', hrr, wa_congr htl htj]
      by_cases hd : deliver c.dw w.qw = true
      · have : (step M X W w c).s.got_w = 1#1 := by rw [hgw, if_pos hd]
        rw [if_pos hd, (wait_arrive_w W w c hqw hd).2, this, if_pos rfl]; rfl
      · have : (step M X W w c).s.got_w = w.s.got_w := by rw [hgw, if_neg hd]
        rw [if_neg hd, this, ← hqw]
    · intro h; rw [hrr]; apply hcurA
      by_cases hd : deliver c.da w.qa = true
      · exact Or.inr hd
      · left; simpa [hga, hd] using h
    · intro h; rw [hrr]; apply hcurB
      by_cases hd : deliver c.dw w.qw = true
      · exact Or.inr hd
      · left; simpa [hgw, hd] using h
    · rw [hrr]; exact hold


/-! ## MAC -/

def el (b : BitVec 16) (k : Nat) : BitVec 4 := b.extractLsb' (4 * k) 4

/-- One tile multiply-accumulate, for element (a, b) of the accumulator tile: the PE adds row a of the A tile
    times column b of the B tile. -/
theorem mac_accEl (s : State) (i : Inputs) (h : s.state = 2#3) (a b : Nat) (ha : a < 4) (hb : b < 4) :
    accEl (next s i) a b = (if s.tl = 0#1 then 0#11 else accEl s a b) +
      (el (abuf s a) 0).signExtend 11 * (el (bbuf s 0) b).signExtend 11 +
      (el (abuf s a) 1).signExtend 11 * (el (bbuf s 1) b).signExtend 11 +
      (el (abuf s a) 2).signExtend 11 * (el (bbuf s 2) b).signExtend 11 +
      (el (abuf s a) 3).signExtend 11 * (el (bbuf s 3) b).signExtend 11 := by
  simp only [accEl, el, abuf, bbuf]
  match a, b, ha, hb with
  | 0, 0, _, _ => exact mac_acc_0_0 s i h
  | 0, 1, _, _ => exact mac_acc_0_1 s i h
  | 0, 2, _, _ => exact mac_acc_0_2 s i h
  | 0, 3, _, _ => exact mac_acc_0_3 s i h
  | 1, 0, _, _ => exact mac_acc_1_0 s i h
  | 1, 1, _, _ => exact mac_acc_1_1 s i h
  | 1, 2, _, _ => exact mac_acc_1_2 s i h
  | 1, 3, _, _ => exact mac_acc_1_3 s i h
  | 2, 0, _, _ => exact mac_acc_2_0 s i h
  | 2, 1, _, _ => exact mac_acc_2_1 s i h
  | 2, 2, _, _ => exact mac_acc_2_2 s i h
  | 2, 3, _, _ => exact mac_acc_2_3 s i h
  | 3, 0, _, _ => exact mac_acc_3_0 s i h
  | 3, 1, _, _ => exact mac_acc_3_1 s i h
  | 3, 2, _, _ => exact mac_acc_3_2 s i h
  | 3, 3, _, _ => exact mac_acc_3_3 s i h

theorem el_xWord (X : Mat) (a l : Nat) (hl : l < 4) : el (xWord X a) l = X (a / 2) (4 * (a % 2) + l) := by
  match l, hl with
  | 0, _ => exact el0 _ _ _ _
  | 1, _ => exact el1 _ _ _ _
  | 2, _ => exact el2 _ _ _ _
  | 3, _ => exact el3 _ _ _ _
theorem el_wWord (W : Mat) (a l : Nat) (hl : l < 4) : el (wWord W a) l = W (a / 2) (4 * (a % 2) + l) := by
  match l, hl with
  | 0, _ => exact el0 _ _ _ _
  | 1, _ => exact el1 _ _ _ _
  | 2, _ => exact el2 _ _ _ _
  | 3, _ => exact el3 _ _ _ _

/-- With both tiles buffered, the PE's products are the terms of the current reduction tile. -/
theorem mac_term (X W : Mat) (s : State) (hb : ∀ k, k < 4 → BufA X s k ∧ BufB W s k) (a b l : Nat)
    (ha : a < 4) (hb' : b < 4) (hl : l < 4) :
    (el (abuf s a) l).signExtend 11 * (el (bbuf s l) b).signExtend 11 =
      term X W (4 * s.ti.toNat + a) (4 * s.tl.toNat + l) (4 * s.tj.toNat + b) := by
  have hL : s.tl.toNat < 2 := s.tl.isLt
  have hJ : s.tj.toNat < 2 := s.tj.isLt
  rw [(hb a ha).1, (hb l hl).2, el_xWord X _ l hl, el_wWord W _ b hb', term]
  have e1 : xa s a / 2 = 4 * s.ti.toNat + a := by simp only [xa]; omega
  have e2 : xa s a % 2 = s.tl.toNat := by simp only [xa]; omega
  have e3 : wa s l / 2 = 4 * s.tl.toNat + l := by simp only [wa]; omega
  have e4 : wa s l % 2 = s.tj.toNat := by simp only [wa]; omega
  rw [e1, e2, e3, e4]

theorem inv_mac (X W : Mat) (w : World State) (c : Choice) (hs : w.s.state = 2#3) (hqa : w.qa = [])
    (hqw : w.qw = []) (hga : w.s.got_a = 0#1) (hgw : w.s.got_w = 0#1) (hr0 : w.s.row = 0#2)
    (hb : ∀ k, k < 4 → BufA X w.s k ∧ BufB W w.s k) (hacc : w.s.tl = 1#1 → AccOK X W w.s 4)
    (hy : YOK X W w.y (fun a => tile a < cur w.s)) : Inv X W (step M X W w c) := by
  obtain ⟨hqa', hqw', hy'⟩ := quiet X W w c (by rw [hs]; decide) (by rw [hs]; decide)
  have hqa0 : (step M X W w c).qa = [] := by rw [hqa', hqa]; simp [deliver]
  have hqw0 : (step M X W w c).qw = [] := by rw [hqw', hqw]; simp [deliver]
  obtain ⟨hrow, hga', hgw', hti, htj, -⟩ := mac_frame w.s (inputs X W w c) hs
  have htl := mac_tl w.s (inputs X W w c) hs
  have hst := mac_state w.s (inputs X W w c) hs
  rw [← step_s] at hrow hga' hgw' hti htj htl hst
  have hycur : YOK X W (step M X W w c).y (fun a => tile a < cur (step M X W w c).s) := by
    rw [hy', cur_congr hti htj]; exact hy
  -- the accumulator after the edge holds the first 4·(tl + 1) terms
  have hnew : AccOK X W (step M X W w c).s (4 * w.s.tl.toNat + 4) := by
    intro a b ha hb'
    rw [step_s, mac_accEl _ _ hs a b ha hb', ← step_s, hti, htj,
      mac_term X W w.s hb a b 0 ha hb' (by omega), mac_term X W w.s hb a b 1 ha hb' (by omega),
      mac_term X W w.s hb a b 2 ha hb' (by omega), mac_term X W w.s hb a b 3 ha hb' (by omega), bsum_add4]
    rcases bv1_cases w.s.tl with h0 | h1
    · simp only [h0, if_pos rfl]
      show _ = bsum 0 _ + _
      simp only [BitVec.add_assoc]; rfl
    · have hne : ¬ w.s.tl = 0#1 := by rw [h1]; decide
      rw [if_neg hne, hacc h1 a b ha hb']
      simp only [h1, BitVec.add_assoc]; rfl
  rcases bv1_cases w.s.tl with h0 | h1
  · -- first reduction tile done: ISSUE the second, rows from 0
    have htl1 : (step M X W w c).s.tl = 1#1 := by rw [htl, h0]; decide
    have hst0 : (step M X W w c).s.state = 0#3 := by rw [hst, h0]; decide
    refine Or.inl ⟨hst0, hqa0, hqw0, by rw [hga', hga], by rw [hgw', hgw], ?_, ?_, hycur⟩
    · intro k hk; rw [hrow, hr0] at hk; simp at hk
    · intro _; have := hnew; rw [h0] at this; exact this
  · -- last reduction tile done: WRITE the tile, rows from 0
    have htl0 : (step M X W w c).s.tl = 0#1 := by rw [htl, h1]; decide
    have hst3 : (step M X W w c).s.state = 3#3 := by rw [hst, h1]; decide
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hst3, hqa0, hqw0, by rw [hga', hga], by rw [hgw', hgw], htl0, ?_, ?_⟩)))
    · have := hnew; rw [h1] at this; exact this
    · intro a ha hP
      apply hycur a ha
      rcases hP with hP | ⟨-, hP⟩
      · exact hP
      · rw [hrow, hr0] at hP; simp at hP


/-! ## WRITE -/

theorem bv2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by bv_decide

/-- With the full sums in the accumulator, the offered word is the right Y word. -/
theorem wr_ok (X W : Mat) (s : State) (i : Inputs) (hacc : AccOK X W s 8) :
    (out s i).wr_data = yWord X W (8 * s.ti.toNat + 2 * s.row.toNat + s.tj.toNat) := by
  have hJ : s.tj.toNat < 2 := s.tj.isLt
  have hr : s.row.toNat < 4 := s.row.isLt
  have e1 : (8 * s.ti.toNat + 2 * s.row.toNat + s.tj.toNat) / 2 = 4 * s.ti.toNat + s.row.toNat := by omega
  have e2 : (8 * s.ti.toNat + 2 * s.row.toNat + s.tj.toNat) % 2 = s.tj.toNat := by omega
  have hel : ∀ j, j < 4 → yElem X W (4 * s.ti.toNat + s.row.toNat) (4 * s.tj.toNat + j) = accEl s s.row.toNat j := by
    intro j hj; rw [yElem_eq, hacc _ j hr hj]
  have hel0 : yElem X W (4 * s.ti.toNat + s.row.toNat) (4 * s.tj.toNat) = accEl s s.row.toNat 0 := hel 0 (by omega)
  simp only [yWord, e1, e2]
  rw [hel 3 (by omega), hel 2 (by omega), hel 1 (by omega), hel0]
  rcases bv2_cases s.row with h | h | h | h
  · rw [out_wr_data0 s i h, row0]; simp only [accEl, h]; rfl
  · rw [out_wr_data1 s i h, row1]; simp only [accEl, h]; rfl
  · rw [out_wr_data2 s i h, row2]; simp only [accEl, h]; rfl
  · rw [out_wr_data3 s i h, row3]; simp only [accEl, h]; rfl

theorem yok_mono (X W : Mat) (y : Nat → Option (BitVec 44)) (P Q : Nat → Prop) (h : ∀ a, a < 16 → Q a → P a)
    (hy : YOK X W y P) : YOK X W y Q := fun a ha hq => hy a ha (h a ha hq)

/-- Committing the word of row r of the current tile extends the written part by that row. -/
theorem yok_write (X W : Mat) (y : Nat → Option (BitVec 44)) (I J r : Nat) (hI : I < 2) (hJ : J < 2) (hr : r < 4)
    (hy : YOK X W y (fun a => tile a < 2 * I + J ∨ (tile a = 2 * I + J ∧ a / 2 % 4 < r))) :
    YOK X W (fun a => if a = 8 * I + 2 * r + J then some (yWord X W (8 * I + 2 * r + J)) else y a)
      (fun a => tile a < 2 * I + J ∨ (tile a = 2 * I + J ∧ a / 2 % 4 < r + 1)) := by
  intro a ha hP
  by_cases e : a = 8 * I + 2 * r + J
  · simp [e]
  · simp only [e, if_false]
    apply hy a ha
    simp only [tile] at hP ⊢
    omega

theorem inv_write (X W : Mat) (w : World State) (c : Choice) (hs : w.s.state = 3#3) (hqa : w.qa = [])
    (hqw : w.qw = []) (hga : w.s.got_a = 0#1) (hgw : w.s.got_w = 0#1) (htl0 : w.s.tl = 0#1)
    (hacc : AccOK X W w.s 8)
    (hy : YOK X W w.y (fun a => tile a < cur w.s ∨ (tile a = cur w.s ∧ a / 2 % 4 < w.s.row.toNat))) :
    Inv X W (step M X W w c) := by
  have hI : w.s.ti.toNat < 2 := w.s.ti.isLt
  have hJ : w.s.tj.toNat < 2 := w.s.tj.isLt
  have hr : w.s.row.toNat < 4 := w.s.row.isLt
  have hqa0 : (step M X W w c).qa = [] := by rw [step_qa, out_rda_req]; simp [hs, hqa, deliver]
  have hqw0 : (step M X W w c).qw = [] := by rw [step_qw, out_rdw_req]; simp [hs, hqw, deliver]
  obtain ⟨hac, htl, hga', hgw'⟩ := write_frame w.s (inputs X W w c) hs
  have hrow := write_row w.s (inputs X W w c) hs
  have htj := write_tj w.s (inputs X W w c) hs
  have hti := write_ti w.s (inputs X W w c) hs
  have hst := write_state w.s (inputs X W w c) hs
  rw [← step_s] at hac htl hga' hgw' hrow htj hti hst
  have hrd : (inputs X W w c).wr_ready = 1#1 ↔ c.rdy = true := ofBool_one _
  simp only [hrd] at hrow htj hti hst
  have hy' : (step M X W w c).y = fun a => if c.rdy = true ∧ a = 8 * w.s.ti.toNat + 2 * w.s.row.toNat + w.s.tj.toNat
      then some (yWord X W (8 * w.s.ti.toNat + 2 * w.s.row.toNat + w.s.tj.toNat)) else w.y a := by
    funext a
    rw [step_y, out_wr_valid, out_wr_addr, addr_toNat, wr_ok X W _ _ hacc]
    simp [hs]
  cases hrdy : c.rdy
  · -- not accepted: everything stays
    simp only [hrdy, Bool.false_eq_true, false_and, if_false] at hrow htj hti hst hy'
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hst, hqa0, hqw0, by rw [hga', hga], by rw [hgw', hgw], by rw [htl, htl0],
      ?_, ?_⟩)))
    · rw [accOK_congr X W hac hti htj]; exact hacc
    · rw [hy', hrow, cur_congr hti htj]; exact hy
  · simp only [hrdy, true_and, if_true] at hrow htj hti hst hy'
    have hY := yok_write X W w.y _ _ _ hI hJ hr hy
    rw [← hy'] at hY
    by_cases h3 : w.s.row = 3#2
    · have hr3 : w.s.row.toNat = 3 := by rw [h3]; decide
      have hrow0 : (step M X W w c).s.row = 0#2 := by rw [hrow, h3]; decide
      simp only [h3, and_true, true_and] at htj hti hst
      have hall : YOK X W (step M X W w c).y (fun a => tile a < cur w.s + 1) := by
        apply yok_mono X W _ _ _ _ hY
        intro a ha hq; simp only [cur, tile] at hq ⊢; omega
      have hissue : (step M X W w c).s.state = 0#3 → cur (step M X W w c).s = cur w.s + 1 →
          Inv X W (step M X W w c) := by
        intro h0 hc
        refine Or.inl ⟨h0, hqa0, hqw0, by rw [hga', hga], by rw [hgw', hgw], ?_, ?_, ?_⟩
        · intro k hk; rw [hrow0] at hk; simp at hk
        · intro h1; rw [htl, htl0] at h1; exact absurd h1 (by decide)
        · rw [hc]; exact hall
      rcases bv1_cases w.s.tj with j0 | j1
      · simp [j0] at htj hti hst
        apply hissue (by rw [hst])
        simp [cur, htj, hti, j0]
      · rcases bv1_cases w.s.ti with i0 | i1
        · simp [j1, i0] at htj hti hst
          apply hissue (by rw [hst])
          simp [cur, htj, hti, j1, i0]
        · simp [j1, i1] at hst
          refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hst, ?_⟩)))
          apply yok_mono X W _ _ _ _ hall
          intro a ha _; simp only [cur, tile, j1, i1]; simp only [BitVec.toNat_ofNat]; omega
    · -- next row of the same tile
      have hrn : (step M X W w c).s.row.toNat = w.s.row.toNat + 1 := by
        rw [hrow]; have : w.s.row.toNat ≠ 3 := fun e => h3 (by rw [BitVec.toNat_eq]; simpa using e)
        rw [BitVec.toNat_add]; simp; omega
      simp only [h3, and_false, if_false] at htj hti hst
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hst, hqa0, hqw0, by rw [hga', hga], by rw [hgw', hgw], by rw [htl, htl0],
        ?_, ?_⟩)))
      · rw [accOK_congr X W hac hti htj]; exact hacc
      · rw [hrn, cur_congr hti htj]; exact hY


/-! ## Safety -/

theorem inv_step (X W : Mat) (w : World State) (c : Choice) (h : Inv X W w) : Inv X W (step M X W w c) := by
  rcases h with ⟨hs, hqa, hqw, hga, hgw, hb, hacc, hy⟩ | ⟨hs, hqa, hqw, hfa, hfw, hb, hacc, hy⟩ |
      ⟨hs, hqa, hqw, hga, hgw, hr0, hb, hacc, hy⟩ | ⟨hs, hqa, hqw, hga, hgw, htl, hacc, hy⟩ | ⟨hs, hy⟩
  · exact inv_issue X W w c hs hqa hqw hga hgw hb hacc hy
  · exact inv_wait X W w c hs hqa hqw hfa hfw hb hacc hy
  · exact inv_mac X W w c hs hqa hqw hga hgw hr0 hb hacc hy
  · exact inv_write X W w c hs hqa hqw hga hgw htl hacc hy
  · exact inv_done X W w c hs hy

theorem inv_run (X W : Mat) (env : Nat → Choice) : ∀ t, Inv X W (run M X W env t)
  | 0 => inv_init X W env
  | t + 1 => inv_step X W _ (env t) (inv_run X W env t)

/-- Whenever the golden raises `done`, every word of the output memory holds X · W. -/
theorem golden_safe_all (X W : Mat) (env : Nat → Choice) (t : Nat) (hd : DoneAt M X W env t) :
    ∀ a, a < 16 → (run M X W env t).y a = some (yWord X W a) := by
  have h4 : (run M X W env t).s.state = 4#3 := by
    have h1 : (out (run M X W env t).s (inputs X W (run M X W env t) (env t))).done = 1#1 := hd
    rw [out_done] at h1
    by_cases h : (run M X W env t).s.state = 4#3
    · exact h
    · rw [if_neg h] at h1; exact absurd h1 (by decide)
  rcases inv_run X W env t with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨-, hy⟩
  all_goals first
    | (rw [h4] at hs; exact absurd hs (by decide))
    | (intro a ha; exact hy a ha trivial)

theorem golden_safe : Safe M := fun X W env t hd _ => golden_safe_all X W env t hd


/-! ## Liveness: a progress measure

`gpos` numbers the golden's steps through the whole computation (22 per output tile: per reduction tile two cycles per
row and one multiply, then four writes; 88 = done). `phi` adds the response flags while waiting. It never decreases,
and it increases in every cycle in which the environment does what the design is waiting for (`ev`). -/

def gpos (s : State) : Nat :=
  if s.state = 0#3 then 22 * cur s + 9 * s.tl.toNat + 2 * s.row.toNat
  else if s.state = 1#3 then 22 * cur s + 9 * s.tl.toNat + 2 * s.row.toNat + 1
  else if s.state = 2#3 then 22 * cur s + 9 * s.tl.toNat + 8
  else if s.state = 3#3 then 22 * cur s + 18 + s.row.toNat
  else 88

def flags (s : State) : Nat := if s.state = 1#3 then 2 * s.got_a.toNat + s.got_w.toNat else 0

def phi (w : World State) : Nat := 4 * gpos w.s + flags w.s

/-- What the design waits for, read off the measure: nothing, an X response, a W response, or wr_ready. -/
def ev (φ : Nat) (c : Choice) : Prop :=
  if 88 ≤ φ / 4 then True
  else if 18 ≤ φ / 4 % 22 then c.rdy = true
  else if φ / 4 % 22 % 9 = 8 ∨ φ / 4 % 22 % 9 % 2 = 0 then True
  else if φ % 4 / 2 = 0 then c.da = true
  else if φ % 4 % 2 = 0 then c.dw = true
  else True

theorem phi_issue (X W : Mat) (w : World State) (c : Choice) (hs : w.s.state = 0#3) (hga : w.s.got_a = 0#1)
    (hgw : w.s.got_w = 0#1) : phi (step M X W w c) = phi w + 4 := by
  have hsq : (step M X W w c).s = issueState w.s := by rw [step_s, issue_next _ _ hs]
  simp only [phi, gpos, flags, hsq, issueState, hs, hga, hgw, cur]
  simp; omega

theorem phi_mac (X W : Mat) (w : World State) (c : Choice) (hs : w.s.state = 2#3) (hr0 : w.s.row = 0#2) :
    phi (step M X W w c) = phi w + 4 := by
  obtain ⟨hrow, -, -, hti, htj, -⟩ := mac_frame w.s (inputs X W w c) hs
  have htl := mac_tl w.s (inputs X W w c) hs
  have hst := mac_state w.s (inputs X W w c) hs
  rw [← step_s] at hrow hti htj htl hst
  have hc := cur_congr hti htj
  rcases bv1_cases w.s.tl with h0 | h1
  · have h1' : (step M X W w c).s.state = 0#3 := by rw [hst, h0]; decide
    have htl1 : (step M X W w c).s.tl = 1#1 := by rw [htl, h0]; decide
    simp only [phi, gpos, flags, hs, h1', hc, htl1, hrow, hr0, h0]; simp <;> omega
  · have h3 : (step M X W w c).s.state = 3#3 := by rw [hst, h1]; decide
    simp only [phi, gpos, flags, hs, h3, hc, hrow, hr0, h1]; simp <;> omega

theorem phi_write (X W : Mat) (w : World State) (c : Choice) (hs : w.s.state = 3#3) :
    phi w ≤ phi (step M X W w c) ∧ (c.rdy = true → phi w < phi (step M X W w c)) := by
  have hI : w.s.ti.toNat < 2 := w.s.ti.isLt
  have hJ : w.s.tj.toNat < 2 := w.s.tj.isLt
  have hr : w.s.row.toNat < 4 := w.s.row.isLt
  have hrow := write_row w.s (inputs X W w c) hs
  have htj := write_tj w.s (inputs X W w c) hs
  have hti := write_ti w.s (inputs X W w c) hs
  have hst := write_state w.s (inputs X W w c) hs
  rw [← step_s] at hrow htj hti hst
  have hrd : (inputs X W w c).wr_ready = 1#1 ↔ c.rdy = true := ofBool_one _
  simp only [hrd] at hrow htj hti hst
  have base : phi w = 4 * (22 * cur w.s + 18 + w.s.row.toNat) := by
    simp only [phi, gpos, flags, hs]; simp <;> omega
  cases hrdy : c.rdy
  · simp only [hrdy, Bool.false_eq_true, false_and, if_false] at hrow htj hti hst
    have : phi (step M X W w c) = phi w := by
      rw [base]; simp only [phi, gpos, flags, hst, cur, hrow, htj, hti]; simp <;> omega
    simp [this]
  · simp only [hrdy, true_and, if_true] at hrow htj hti hst
    suffices phi w < phi (step M X W w c) from ⟨Nat.le_of_lt this, fun _ => this⟩
    rw [base]
    by_cases h3 : w.s.row = 3#2
    · have hr3 : w.s.row.toNat = 3 := by rw [h3]; decide
      simp only [h3, true_and] at htj hti hst
      rcases bv1_cases w.s.tj with j0 | j1
      · simp [j0] at htj hti hst
        simp only [phi, gpos, flags, hst, cur, htj, hti, hrow, h3, j0, hr3]; simp <;> omega
      · rcases bv1_cases w.s.ti with i0 | i1
        · simp [j1, i0] at htj hti hst
          simp only [phi, gpos, flags, hst, cur, htj, hti, hrow, h3, j1, i0, hr3]; simp <;> omega
        · simp [j1, i1] at hst
          simp only [phi, gpos, flags, hst, cur, j1, i1, hr3]; simp <;> omega
    · have hrn : (step M X W w c).s.row.toNat = w.s.row.toNat + 1 := by
        rw [hrow]; have : w.s.row.toNat ≠ 3 := fun e => h3 (by rw [BitVec.toNat_eq]; simpa using e)
        rw [BitVec.toNat_add]; simp <;> omega
      simp only [h3, and_false, if_false] at htj hti hst
      simp only [phi, gpos, flags, hst, cur, htj, hti, hrn]; simp <;> omega


theorem ev_wait (g f : Nat) (hf : f < 4) (hg : g % 22 < 18) (hg88 : g < 88) (hodd : g % 22 % 9 % 2 = 1)
    (c : Choice) : ev (4 * g + f) c ↔ ((f / 2 = 0 → c.da = true) ∧ (f / 2 ≠ 0 → f % 2 = 0 → c.dw = true)) := by
  have e1 : (4 * g + f) / 4 = g := by omega
  have e2 : (4 * g + f) % 4 = f := by omega
  simp only [ev, e1, e2]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases h1 : f / 2 = 0
  · simp [h1]
  · by_cases h2 : f % 2 = 0 <;> simp [h1, h2]

theorem wait_arith : ∀ c, c < 4 → ∀ d, d < 2 → ∀ e, e < 4 →
    (22 * c + 9 * d + 2 * e + 1) % 22 < 18 ∧ 22 * c + 9 * d + 2 * e + 1 < 88 ∧
    (22 * c + 9 * d + 2 * e + 1) % 22 % 9 % 2 = 1 := by decide

theorem deliver_wait_a (w : World State) (c : Choice)
    (hqa : w.qa = (if w.s.got_a = 1#1 then [] else [xa w.s w.s.row.toNat])) :
    deliver c.da w.qa = (c.da && decide (w.s.got_a = 0#1)) := by
  rcases bv1_cases w.s.got_a with h | h <;> simp [deliver, hqa, h]
theorem deliver_wait_w (w : World State) (c : Choice)
    (hqw : w.qw = (if w.s.got_w = 1#1 then [] else [wa w.s w.s.row.toNat])) :
    deliver c.dw w.qw = (c.dw && decide (w.s.got_w = 0#1)) := by
  rcases bv1_cases w.s.got_w with h | h <;> simp [deliver, hqw, h]

theorem phi_wait (X W : Mat) (w : World State) (c : Choice) (hs : w.s.state = 1#3)
    (hqa : w.qa = (if w.s.got_a = 1#1 then [] else [xa w.s w.s.row.toNat]))
    (hqw : w.qw = (if w.s.got_w = 1#1 then [] else [wa w.s w.s.row.toNat])) :
    phi w ≤ phi (step M X W w c) ∧ (ev (phi w) c → phi w < phi (step M X W w c)) := by
  have hI : w.s.ti.toNat < 2 := w.s.ti.isLt
  have hJ : w.s.tj.toNat < 2 := w.s.tj.isLt
  have hL : w.s.tl.toNat < 2 := w.s.tl.isLt
  have hr : w.s.row.toNat < 4 := w.s.row.isLt
  have hA : w.s.got_a.toNat < 2 := w.s.got_a.isLt
  have hB : w.s.got_w.toNat < 2 := w.s.got_w.isLt
  obtain ⟨hti, htj, htl, -⟩ := wait_frame w.s (inputs X W w c) hs
  have hga := wait_got_a w.s (inputs X W w c) hs
  have hgw := wait_got_w w.s (inputs X W w c) hs
  have hrow := wait_row w.s (inputs X W w c) hs
  have hst := wait_state w.s (inputs X W w c) hs
  rw [← step_s] at hti htj htl hga hgw hrow hst
  have hva : (inputs X W w c).rda_valid = 1#1 ↔ deliver c.da w.qa = true := ofBool_one _
  have hvw : (inputs X W w c).rdw_valid = 1#1 ↔ deliver c.dw w.qw = true := ofBool_one _
  simp only [hva, hvw, deliver_wait_a w c hqa, deliver_wait_w w c hqw] at hga hgw hrow hst
  have hc := cur_congr hti htj
  have hcur : cur w.s < 4 := by simp only [cur]; omega
  have hphi : phi w = 4 * (22 * cur w.s + 9 * w.s.tl.toNat + 2 * w.s.row.toNat + 1) +
      (2 * w.s.got_a.toNat + w.s.got_w.toNat) := by simp only [phi, gpos, flags, hs]; simp
  have hev : ev (phi w) c ↔ ((2 * w.s.got_a.toNat + w.s.got_w.toNat) / 2 = 0 → c.da = true) ∧
      ((2 * w.s.got_a.toNat + w.s.got_w.toNat) / 2 ≠ 0 → (2 * w.s.got_a.toNat + w.s.got_w.toNat) % 2 = 0 →
        c.dw = true) := by
    rw [hphi]
    exact ev_wait (22 * cur w.s + 9 * w.s.tl.toNat + 2 * w.s.row.toNat + 1)
      (2 * w.s.got_a.toNat + w.s.got_w.toNat) (by omega) (wait_arith _ hcur _ hL _ hr).1
      (wait_arith _ hcur _ hL _ hr).2.1 (wait_arith _ hcur _ hL _ hr).2.2 c
  rw [hev]
  have hrn : w.s.row ≠ 3#2 → (w.s.row + 1#2).toNat = w.s.row.toNat + 1 := by
    intro h3; have : w.s.row.toNat ≠ 3 := fun e => h3 (by rw [BitVec.toNat_eq]; simpa using e)
    rw [BitVec.toNat_add]; simp; omega
  have hr3 := row_eq_iff w.s.row 3 (by omega)
  simp only [hr3] at hst
  rcases bv1_cases w.s.got_a with ha | ha <;> rcases bv1_cases w.s.got_w with hb | hb <;>
    cases hda : c.da <;> cases hdw : c.dw <;> by_cases h3 : w.s.row.toNat = 3 <;>
    simp [ha, hb, hda, hdw, h3] at hga hgw hrow hst ⊢ <;>
    simp only [phi, gpos, flags, hs, hst, hc, htl, hrow, hga, hgw, ha, hb] <;> simp [h3] <;> omega


theorem ev_true (g f : Nat) (hf : f < 4) (hg : g < 88) (hb : g % 22 < 18 ∧ (g % 22 % 9 = 8 ∨ g % 22 % 9 % 2 = 0))
    (c : Choice) : ev (4 * g + f) c := by
  have e1 : (4 * g + f) / 4 = g := by omega
  simp only [ev, e1]
  rw [if_neg (by omega), if_neg (by omega), if_pos hb.2]; trivial

theorem ev_write (g f : Nat) (hf : f < 4) (hg : g < 88) (hb : 18 ≤ g % 22) (c : Choice) :
    ev (4 * g + f) c ↔ c.rdy = true := by
  have e1 : (4 * g + f) / 4 = g := by omega
  simp only [ev, e1]
  rw [if_neg (by omega), if_pos hb]

theorem issue_arith : ∀ c, c < 4 → ∀ d, d < 2 → ∀ e, e < 4 →
    22 * c + 9 * d + 2 * e < 88 ∧ (22 * c + 9 * d + 2 * e) % 22 < 18 ∧
    ((22 * c + 9 * d + 2 * e) % 22 % 9 = 8 ∨ (22 * c + 9 * d + 2 * e) % 22 % 9 % 2 = 0) := by decide
theorem mac_arith : ∀ c, c < 4 → ∀ d, d < 2 →
    22 * c + 9 * d + 8 < 88 ∧ (22 * c + 9 * d + 8) % 22 < 18 ∧
    ((22 * c + 9 * d + 8) % 22 % 9 = 8 ∨ (22 * c + 9 * d + 8) % 22 % 9 % 2 = 0) := by decide
theorem write_arith : ∀ c, c < 4 → ∀ e, e < 4 → 22 * c + 18 + e < 88 ∧ 18 ≤ (22 * c + 18 + e) % 22 := by decide

/-- The measure never decreases, and it increases when the environment does what the design waits for. -/
theorem phi_step (X W : Mat) (w : World State) (c : Choice) (h : Inv X W w) :
    phi w ≤ phi (step M X W w c) ∧ (w.s.state ≠ 4#3 → ev (phi w) c → phi w < phi (step M X W w c)) := by
  have hI : w.s.ti.toNat < 2 := w.s.ti.isLt
  have hJ : w.s.tj.toNat < 2 := w.s.tj.isLt
  have hL : w.s.tl.toNat < 2 := w.s.tl.isLt
  have hr : w.s.row.toNat < 4 := w.s.row.isLt
  have hcur : cur w.s < 4 := by simp only [cur]; omega
  rcases h with ⟨hs, -, -, hga, hgw, -⟩ | ⟨hs, hqa, hqw, -⟩ | ⟨hs, -, -, -, -, hr0, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩
  · have := phi_issue X W w c hs hga hgw; exact ⟨by omega, fun _ _ => by omega⟩
  · obtain ⟨h1, h2⟩ := phi_wait X W w c hs hqa hqw; exact ⟨h1, fun _ => h2⟩
  · have := phi_mac X W w c hs hr0; exact ⟨by omega, fun _ _ => by omega⟩
  · obtain ⟨h1, h2⟩ := phi_write X W w c hs
    refine ⟨h1, fun _ he => h2 ?_⟩
    have hphi : phi w = 4 * (22 * cur w.s + 18 + w.s.row.toNat) + 0 := by
      simp only [phi, gpos, flags, hs]; simp
    rw [hphi] at he
    exact (ev_write _ 0 (by omega) (write_arith _ hcur _ hr).1 (write_arith _ hcur _ hr).2 c).mp he
  · have h4 : (step M X W w c).s.state = 4#3 := by rw [step_s]; exact done_state _ _ hs
    have : phi (step M X W w c) = phi w := by simp only [phi, gpos, flags, hs, h4]; simp
    exact ⟨by omega, fun h => absurd hs h⟩

/-- While the design is not done, the measure reads as "something to wait for or do"; and it is below 352. -/
theorem phi_lt (X W : Mat) (w : World State) (h : Inv X W w) (hn : w.s.state ≠ 4#3) : phi w < 352 := by
  have hI : w.s.ti.toNat < 2 := w.s.ti.isLt
  have hJ : w.s.tj.toNat < 2 := w.s.tj.isLt
  have hL : w.s.tl.toNat < 2 := w.s.tl.isLt
  have hr : w.s.row.toNat < 4 := w.s.row.isLt
  have hA : w.s.got_a.toNat < 2 := w.s.got_a.isLt
  have hB : w.s.got_w.toNat < 2 := w.s.got_w.isLt
  have hcur : cur w.s < 4 := by simp only [cur]; omega
  rcases h with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩
  all_goals first
    | exact absurd hs hn
    | (simp only [phi, gpos, flags, hs]; simp <;> omega)

theorem phi_done (X W : Mat) (w : World State) (_h : Inv X W w) (hd : w.s.state = 4#3) : phi w = 352 := by
  simp only [phi, gpos, flags, hd]; simp

/-- The thing the design waits for at measure `φ` happens infinitely often in a fair environment. -/
theorem fair_ev (env : Nat → Choice) (hf : Fair env) (φ t : Nat) : ∃ u, t ≤ u ∧ ev φ (env u) := by
  obtain ⟨fa, fw, fr⟩ := hf
  unfold ev
  by_cases h1 : 88 ≤ φ / 4
  · exact ⟨t, Nat.le_refl t, by rw [if_pos h1]; trivial⟩
  by_cases h2 : 18 ≤ φ / 4 % 22
  · obtain ⟨u, hu, hr⟩ := fr t; exact ⟨u, hu, by rw [if_neg h1, if_pos h2]; exact hr⟩
  by_cases h3 : φ / 4 % 22 % 9 = 8 ∨ φ / 4 % 22 % 9 % 2 = 0
  · exact ⟨t, Nat.le_refl t, by rw [if_neg h1, if_neg h2, if_pos h3]; trivial⟩
  by_cases h4 : φ % 4 / 2 = 0
  · obtain ⟨u, hu, ha⟩ := fa t; exact ⟨u, hu, by rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]; exact ha⟩
  by_cases h5 : φ % 4 % 2 = 0
  · obtain ⟨u, hu, hw⟩ := fw t
    exact ⟨u, hu, by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]; exact hw⟩
  · exact ⟨t, Nat.le_refl t, by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]; trivial⟩

theorem phi_mono (X W : Mat) (env : Nat → Choice) (t : Nat) :
    ∀ k, phi (run M X W env t) ≤ phi (run M X W env (t + k))
  | 0 => Nat.le_refl _
  | k + 1 => Nat.le_trans (phi_mono X W env t k) (phi_step X W _ (env (t + k)) (inv_run X W env (t + k))).1

theorem phi_up (X W : Mat) (env : Nat → Choice) (hf : Fair env) (t : Nat)
    (hn : (run M X W env t).s.state ≠ 4#3) : ∃ u, phi (run M X W env t) < phi (run M X W env u) := by
  obtain ⟨u, htu, he⟩ := fair_ev env hf (phi (run M X W env t)) t
  obtain ⟨k, rfl⟩ : ∃ k, u = t + k := ⟨u - t, by omega⟩
  have hm := phi_mono X W env t k
  by_cases hlt : phi (run M X W env t) < phi (run M X W env (t + k))
  · exact ⟨t + k, hlt⟩
  · have heq : phi (run M X W env (t + k)) = phi (run M X W env t) := by omega
    have hinv := inv_run X W env (t + k)
    have hn' : (run M X W env (t + k)).s.state ≠ 4#3 := by
      intro h4
      have := phi_done X W _ hinv h4
      have := phi_lt X W _ (inv_run X W env t) hn
      omega
    rw [← heq] at he
    have hup := (phi_step X W _ (env (t + k)) hinv).2 hn' he
    exact ⟨t + k + 1, by rw [← heq]; exact hup⟩

theorem golden_reach (X W : Mat) (env : Nat → Choice) (hf : Fair env) :
    ∀ n, ∃ t, n ≤ phi (run M X W env t) ∨ (run M X W env t).s.state = 4#3
  | 0 => ⟨0, Or.inl (Nat.zero_le _)⟩
  | n + 1 => by
    obtain ⟨t, ht⟩ := golden_reach X W env hf n
    by_cases h4 : (run M X W env t).s.state = 4#3
    · exact ⟨t, Or.inr h4⟩
    by_cases hn : n + 1 ≤ phi (run M X W env t)
    · exact ⟨t, Or.inl hn⟩
    obtain ⟨u, hu⟩ := phi_up X W env hf t h4
    rcases ht with ht | ht
    · exact ⟨u, Or.inl (by omega)⟩
    · exact absurd ht h4

theorem golden_live : Live M := by
  intro X W env hf
  obtain ⟨t, ht⟩ := golden_reach X W env hf 352
  have h4 : (run M X W env t).s.state = 4#3 := by
    rcases ht with ht | ht
    · by_cases h : (run M X W env t).s.state = 4#3
      · exact h
      · have := phi_lt X W _ (inv_run X W env t) h; omega
    · exact ht
  refine ⟨t, ?_⟩
  show (out (run M X W env t).s (inputs X W (run M X W env t) (env t))).done = 1#1
  rw [out_done, if_pos h4]

/-- **The golden `accel_core` meets the task-level contract**: for every X and W and every protocol-conforming
    environment, the output memory holds X · W at the first `done`, and under a fair environment `done` rises. -/
theorem golden_correct : TaskCorrect GoldenCircuit.machine := ⟨golden_safe, golden_live⟩

end AccelProof
