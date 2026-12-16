import Spec
import AccelProof
open SpireSemantics Interface AccelTask GoldenCircuit AccelCircuit AccelProof AccelBounded

/-! # The golden `accel_core` meets C2 with the bound 1000 (AccelBounded.Contract 1000)

`gpos` (AccelProof) numbers the golden's steps, 22 per output tile, 88 = done: per reduction tile two positions per
row (ISSUE, WAIT) and one multiply (MAC), then four writes (WRITE). It never decreases. Under `BoundedFair d` it
advances by one within one cycle at an ISSUE or MAC position, and within `d` cycles at a WAIT or WRITE position: the
next window of `d` cycles contains an X response, a W response and a cycle with `wr_ready` high. At WAIT both responses
must fall into the same window, which needs the two response flags tracked through it (`wait_window`) and the fact
that the golden is never in WAIT with both flags set (`nb_run`). Summing the costs: `done` by cycle
`S d 88 = 48 d + 40`, i.e. 88 for `d = 1` (the deterministic environment) and 1000 for `d = 20`.

The bound is tight in this model: an environment that answers each request on the last cycle of its window and
raises `wr_ready` only every `d` cycles makes every WAIT and every WRITE take `d` cycles. -/
namespace AccelBoundedProof

/-! ## Positions and their costs -/

abbrev waitPos (g : Nat) : Prop := g % 22 < 18 ∧ g % 22 % 9 % 2 = 1
abbrev writePos (g : Nat) : Prop := 18 ≤ g % 22

def cost (d g : Nat) : Nat := if waitPos g then d else if writePos g then d else 1

/-- Cycles by which position `g` is reached at the latest. -/
def S (d : Nat) : Nat → Nat
  | 0 => 0
  | g + 1 => S d g + cost d g

theorem S_1 : S 1 88 = 88 := by decide
theorem S_20 : S 20 88 = 1000 := by decide

/-! ## The position never decreases -/

theorem flags_lt (s : State) : flags s < 4 := by
  have hA : s.got_a.toNat < 2 := s.got_a.isLt
  have hB : s.got_w.toNat < 2 := s.got_w.isLt
  simp only [flags]; split <;> omega

theorem gpos_mono (X W : Mat) (env : Nat → Choice) (t k : Nat) :
    gpos (run M X W env t).s ≤ gpos (run M X W env (t + k)).s := by
  have h := phi_mono X W env t k
  have h1 := flags_lt (run M X W env t).s
  have h2 := flags_lt (run M X W env (t + k)).s
  simp only [phi] at h; omega

theorem gpos_mono' (X W : Mat) (env : Nat → Choice) {t u : Nat} (h : t ≤ u) :
    gpos (run M X W env t).s ≤ gpos (run M X W env u).s := by
  obtain ⟨k, rfl⟩ : ∃ k, u = t + k := ⟨u - t, by omega⟩
  exact gpos_mono X W env t k

/-! ## The state at a position -/

theorem bounds (s : State) : s.ti.toNat < 2 ∧ s.tj.toNat < 2 ∧ s.tl.toNat < 2 ∧ s.row.toNat < 4 :=
  ⟨s.ti.isLt, s.tj.isLt, s.tl.isLt, s.row.isLt⟩

theorem cur_lt (s : State) : cur s < 4 := by
  have := s.ti.isLt; have := s.tj.isLt; simp only [cur]; omega

theorem gpos0 {s : State} (h : s.state = 0#3) : gpos s = 22 * cur s + 9 * s.tl.toNat + 2 * s.row.toNat := by
  simp [gpos, h]
theorem gpos1 {s : State} (h : s.state = 1#3) : gpos s = 22 * cur s + 9 * s.tl.toNat + 2 * s.row.toNat + 1 := by
  simp [gpos, h]
theorem gpos2 {s : State} (h : s.state = 2#3) : gpos s = 22 * cur s + 9 * s.tl.toNat + 8 := by simp [gpos, h]
theorem gpos3 {s : State} (h : s.state = 3#3) : gpos s = 22 * cur s + 18 + s.row.toNat := by simp [gpos, h]
theorem gpos4 {s : State} (h : s.state = 4#3) : gpos s = 88 := by simp [gpos, h]

theorem ar_issue : ∀ c, c < 4 → ∀ l, l < 2 → ∀ r, r < 4 →
    22 * c + 9 * l + 2 * r < 88 ∧ ¬ waitPos (22 * c + 9 * l + 2 * r) ∧ ¬ writePos (22 * c + 9 * l + 2 * r) := by
  decide
theorem ar_wait : ∀ c, c < 4 → ∀ l, l < 2 → ∀ r, r < 4 →
    22 * c + 9 * l + 2 * r + 1 < 88 ∧ waitPos (22 * c + 9 * l + 2 * r + 1) ∧
    ¬ writePos (22 * c + 9 * l + 2 * r + 1) := by decide
theorem ar_mac : ∀ c, c < 4 → ∀ l, l < 2 →
    22 * c + 9 * l + 8 < 88 ∧ ¬ waitPos (22 * c + 9 * l + 8) ∧ ¬ writePos (22 * c + 9 * l + 8) := by decide
theorem ar_write : ∀ c, c < 4 → ∀ r, r < 4 →
    22 * c + 18 + r < 88 ∧ ¬ waitPos (22 * c + 18 + r) ∧ writePos (22 * c + 18 + r) := by decide

/-- The kind of a position determines the controller state (with `Inv`, which rules out the unused encodings). -/
theorem state_of_pos (X W : Mat) (w : World State) (h : Inv X W w) (hg : gpos w.s < 88) :
    (waitPos (gpos w.s) → w.s.state = 1#3) ∧ (writePos (gpos w.s) → w.s.state = 3#3) ∧
    (¬ waitPos (gpos w.s) → ¬ writePos (gpos w.s) → w.s.state = 0#3 ∨ (w.s.state = 2#3 ∧ w.s.row = 0#2)) := by
  obtain ⟨-, -, hL, hR⟩ := bounds w.s
  have hc := cur_lt w.s
  rcases h with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -, -, -, -, hr0, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩
  · rw [gpos0 hs]; have a := ar_issue _ hc _ hL _ hR
    exact ⟨fun h => absurd h a.2.1, fun h => absurd h a.2.2, fun _ _ => Or.inl hs⟩
  · rw [gpos1 hs]; have a := ar_wait _ hc _ hL _ hR
    exact ⟨fun _ => hs, fun h => absurd h a.2.2, fun h => absurd a.2.1 h⟩
  · rw [gpos2 hs]; have a := ar_mac _ hc _ hL
    exact ⟨fun h => absurd h a.2.1, fun h => absurd h a.2.2, fun _ _ => Or.inr ⟨hs, hr0⟩⟩
  · rw [gpos3 hs]; have a := ar_write _ hc _ hR
    exact ⟨fun h => absurd h a.2.1, fun _ => hs, fun _ h => absurd a.2.2 h⟩
  · rw [gpos4 hs] at hg; exact absurd hg (by decide)

theorem pos_write (w : World State) (hs : w.s.state = 3#3) : writePos (gpos w.s) ∧ gpos w.s < 88 := by
  rw [gpos3 hs]; have a := ar_write _ (cur_lt w.s) _ (bounds w.s).2.2.2
  exact ⟨a.2.2, a.1⟩

/-! ## One step at each kind of position -/

theorem gpos_issue (X W : Mat) (w : World State) (c : Choice) (hs : w.s.state = 0#3) :
    gpos (step M X W w c).s = gpos w.s + 1 := by
  have hsq : (step M X W w c).s = issueState w.s := by rw [step_s, issue_next _ _ hs]
  simp only [gpos, hsq, issueState, hs, cur]; simp <;> omega

theorem gpos_mac (X W : Mat) (w : World State) (c : Choice) (hs : w.s.state = 2#3) (hr0 : w.s.row = 0#2) :
    gpos (step M X W w c).s = gpos w.s + 1 := by
  obtain ⟨hrow, -, -, hti, htj, -⟩ := mac_frame w.s (inputs X W w c) hs
  have htl := mac_tl w.s (inputs X W w c) hs
  have hst := mac_state w.s (inputs X W w c) hs
  rw [← step_s] at hrow hti htj htl hst
  have hc := cur_congr hti htj
  rcases bv1_cases w.s.tl with h0 | h1
  · have h1' : (step M X W w c).s.state = 0#3 := by rw [hst, h0]; decide
    have htl1 : (step M X W w c).s.tl = 1#1 := by rw [htl, h0]; decide
    simp only [gpos, hs, h1', hc, htl1, hrow, hr0, h0]; simp <;> omega
  · have h3 : (step M X W w c).s.state = 3#3 := by rw [hst, h1]; decide
    simp only [gpos, hs, h3, hc, hrow, hr0, h1]; simp <;> omega

theorem gpos_write (X W : Mat) (w : World State) (c : Choice) (hs : w.s.state = 3#3) (htl0 : w.s.tl = 0#1)
    (hrdy : c.rdy = true) : gpos (step M X W w c).s = gpos w.s + 1 := by
  have hI : w.s.ti.toNat < 2 := w.s.ti.isLt
  have hJ : w.s.tj.toNat < 2 := w.s.tj.isLt
  have hr : w.s.row.toNat < 4 := w.s.row.isLt
  have hrow := write_row w.s (inputs X W w c) hs
  have htj := write_tj w.s (inputs X W w c) hs
  have hti := write_ti w.s (inputs X W w c) hs
  have hst := write_state w.s (inputs X W w c) hs
  obtain ⟨-, htl, -, -⟩ := write_frame w.s (inputs X W w c) hs
  rw [← step_s] at hrow htj hti hst htl
  rw [htl0] at htl
  have hrd : (inputs X W w c).wr_ready = 1#1 ↔ c.rdy = true := ofBool_one _
  simp only [hrd] at hrow htj hti hst
  simp only [hrdy, true_and, if_true] at hrow htj hti hst
  have base : gpos w.s = 22 * cur w.s + 18 + w.s.row.toNat := gpos3 hs
  have hcur : cur w.s = 2 * w.s.ti.toNat + w.s.tj.toNat := rfl
  rw [base]
  by_cases h3 : w.s.row = 3#2
  · have hr3 : w.s.row.toNat = 3 := by rw [h3]; decide
    simp only [h3, true_and] at htj hti hst
    rcases bv1_cases w.s.tj with j0 | j1
    · simp [j0] at htj hti hst
      simp only [gpos, hst, cur, htj, hti, htl, hrow, h3, j0]; simp <;> omega
    · rcases bv1_cases w.s.ti with i0 | i1
      · simp [j1, i0] at htj hti hst
        simp only [gpos, hst, cur, htj, hti, htl, hrow, h3, j1, i0]; simp <;> omega
      · simp [j1, i1] at hst
        simp only [gpos, hst, cur, j1, i1, hr3]; simp <;> omega
  · have hrn : (step M X W w c).s.row.toNat = w.s.row.toNat + 1 := by
      rw [hrow]; have : w.s.row.toNat ≠ 3 := fun e => h3 (by rw [BitVec.toNat_eq]; simpa using e)
      rw [BitVec.toNat_add]; simp <;> omega
    simp only [h3, if_false] at htj hti hst
    simp only [gpos, hst, cur, htj, hti, hrn]; simp <;> omega

/-- WAIT: with both rows in (now or earlier) the position advances; otherwise the design stays in WAIT at the same
    position and each flag records whether its response has arrived. -/
theorem wait_step (X W : Mat) (w : World State) (c : Choice) (hs : w.s.state = 1#3)
    (hqa : w.qa = (if w.s.got_a = 1#1 then [] else [xa w.s w.s.row.toNat]))
    (hqw : w.qw = (if w.s.got_w = 1#1 then [] else [wa w.s w.s.row.toNat])) :
    ((w.s.got_a = 1#1 ∨ c.da = true) ∧ (w.s.got_w = 1#1 ∨ c.dw = true) →
      gpos (step M X W w c).s = gpos w.s + 1 ∧ (step M X W w c).s.state ≠ 1#3) ∧
    (¬ ((w.s.got_a = 1#1 ∨ c.da = true) ∧ (w.s.got_w = 1#1 ∨ c.dw = true)) →
      (step M X W w c).s.state = 1#3 ∧ gpos (step M X W w c).s = gpos w.s ∧
      ((step M X W w c).s.got_a = 1#1 ↔ (w.s.got_a = 1#1 ∨ c.da = true)) ∧
      ((step M X W w c).s.got_w = 1#1 ↔ (w.s.got_w = 1#1 ∨ c.dw = true))) := by
  have hI : w.s.ti.toNat < 2 := w.s.ti.isLt
  have hJ : w.s.tj.toNat < 2 := w.s.tj.isLt
  have hL : w.s.tl.toNat < 2 := w.s.tl.isLt
  have hr : w.s.row.toNat < 4 := w.s.row.isLt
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
  have hr3 := row_eq_iff w.s.row 3 (by omega)
  simp only [hr3] at hst
  rcases bv1_cases w.s.got_a with ha | ha <;> rcases bv1_cases w.s.got_w with hb | hb <;>
    cases hda : c.da <;> cases hdw : c.dw <;> by_cases h3 : w.s.row.toNat = 3 <;>
    simp [ha, hb, hda, hdw, h3] at hga hgw hrow hst ⊢ <;>
    simp only [gpos, hs, hst, hc, htl, hrow, hga, hgw] <;> simp [h3] <;> omega

/-! ## The golden is never in WAIT with both rows in (it leaves WAIT in the cycle the second one arrives) -/

theorem wait_queues {X W : Mat} {w : World State} (h : Inv X W w) (hs : w.s.state = 1#3) :
    w.qa = (if w.s.got_a = 1#1 then [] else [xa w.s w.s.row.toNat]) ∧
    w.qw = (if w.s.got_w = 1#1 then [] else [wa w.s w.s.row.toNat]) := by
  rcases h with ⟨h1, -⟩ | ⟨-, hqa, hqw, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [hs] at h1; exact absurd h1 (by decide)
  · exact ⟨hqa, hqw⟩
  all_goals (rw [hs] at h1; exact absurd h1 (by decide))

theorem nb_step (X W : Mat) (w : World State) (c : Choice) (h : Inv X W w) :
    (step M X W w c).s.state = 1#3 → ¬ ((step M X W w c).s.got_a = 1#1 ∧ (step M X W w c).s.got_w = 1#1) := by
  intro h1 hboth
  have hinv := h
  rcases h with ⟨hs, -, -, hga, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩
  · have hsq : (step M X W w c).s = issueState w.s := by rw [step_s, issue_next _ _ hs]
    have := hboth.1; rw [hsq] at this; simp only [issueState] at this; rw [hga] at this
    exact absurd this (by decide)
  · obtain ⟨hqa, hqw⟩ := wait_queues hinv hs
    obtain ⟨hlv, hst⟩ := wait_step X W w c hs hqa hqw
    by_cases hb : (w.s.got_a = 1#1 ∨ c.da = true) ∧ (w.s.got_w = 1#1 ∨ c.dw = true)
    · exact (hlv hb).2 h1
    · obtain ⟨-, -, ha, hw⟩ := hst hb
      exact hb ⟨ha.mp hboth.1, hw.mp hboth.2⟩
  · rw [step_s, mac_state _ _ hs] at h1; split at h1 <;> exact absurd h1 (by decide)
  · rw [step_s, write_state _ _ hs] at h1; repeat' split at h1
    all_goals exact absurd h1 (by decide)
  · rw [step_s, done_state _ _ hs] at h1; exact absurd h1 (by decide)

theorem nb_run (X W : Mat) (env : Nat → Choice) :
    ∀ t, (run M X W env t).s.state = 1#3 → ¬ ((run M X W env t).s.got_a = 1#1 ∧ (run M X W env t).s.got_w = 1#1)
  | 0 => by intro h; simp [run, M, GoldenCircuit.machine, GoldenCircuit.init] at h
  | t + 1 => nb_step X W _ (env t) (inv_run X W env t)

/-! ## Within one window: WAIT and WRITE advance -/

theorem wait_window (X W : Mat) (env : Nat → Choice) (d : Nat) (hb : BoundedFair d env) (t0 : Nat)
    (hs : (run M X W env t0).s.state = 1#3) :
    gpos (run M X W env t0).s + 1 ≤ gpos (run M X W env (t0 + d)).s := by
  have key : ∀ k, gpos (run M X W env t0).s + 1 ≤ gpos (run M X W env (t0 + k)).s ∨
      ((run M X W env (t0 + k)).s.state = 1#3 ∧ gpos (run M X W env (t0 + k)).s = gpos (run M X W env t0).s ∧
       ((∃ j, j < k ∧ (env (t0 + j)).da = true) → (run M X W env (t0 + k)).s.got_a = 1#1) ∧
       ((∃ j, j < k ∧ (env (t0 + j)).dw = true) → (run M X W env (t0 + k)).s.got_w = 1#1)) := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨hs, rfl, fun ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _),
                fun ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      have hrun : run M X W env (t0 + (k + 1)) = step M X W (run M X W env (t0 + k)) (env (t0 + k)) := rfl
      rcases ih with hl | ⟨hs', hg, ha, hw⟩
      · exact Or.inl (Nat.le_trans hl (gpos_mono X W env (t0 + k) 1))
      · obtain ⟨hqa, hqw⟩ := wait_queues (inv_run X W env (t0 + k)) hs'
        obtain ⟨hlv, hst⟩ := wait_step X W _ (env (t0 + k)) hs' hqa hqw
        by_cases hboth : ((run M X W env (t0 + k)).s.got_a = 1#1 ∨ (env (t0 + k)).da = true) ∧
            ((run M X W env (t0 + k)).s.got_w = 1#1 ∨ (env (t0 + k)).dw = true)
        · left; rw [hrun, (hlv hboth).1, hg]; exact Nat.le_refl _
        · right
          obtain ⟨h1, h2, h3, h4⟩ := hst hboth
          rw [hrun]
          refine ⟨h1, h2.trans hg, fun ⟨j, hj, hd⟩ => h3.mpr ?_, fun ⟨j, hj, hd⟩ => h4.mpr ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
            · exact Or.inl (ha ⟨j, hj, hd⟩)
            · exact Or.inr hd
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
            · exact Or.inl (hw ⟨j, hj, hd⟩)
            · exact Or.inr hd
  rcases key d with h | ⟨hs', -, ha, hw⟩
  · exact h
  · exfalso
    obtain ⟨⟨ua, hua1, hua2, hda⟩, ⟨uw, huw1, huw2, hdw⟩, -⟩ := hb t0
    have e1 : t0 + (ua - t0) = ua := by omega
    have e2 : t0 + (uw - t0) = uw := by omega
    exact nb_run X W env (t0 + d) hs' ⟨ha ⟨ua - t0, by omega, by rw [e1]; exact hda⟩,
      hw ⟨uw - t0, by omega, by rw [e2]; exact hdw⟩⟩

theorem write_window (X W : Mat) (env : Nat → Choice) (d : Nat) (hb : BoundedFair d env) (t0 : Nat)
    (hs : (run M X W env t0).s.state = 3#3) :
    gpos (run M X W env t0).s + 1 ≤ gpos (run M X W env (t0 + d)).s := by
  obtain ⟨-, -, ⟨u, hu1, hu2, hr⟩⟩ := hb t0
  have hm := gpos_mono' X W env hu1
  by_cases hgt : gpos (run M X W env t0).s + 1 ≤ gpos (run M X W env u).s
  · exact Nat.le_trans hgt (gpos_mono' X W env (by omega : u ≤ t0 + d))
  · have heq : gpos (run M X W env u).s = gpos (run M X W env t0).s := by omega
    obtain ⟨hk, hlt⟩ := pos_write _ hs
    have hsu : (run M X W env u).s.state = 3#3 :=
      (state_of_pos X W _ (inv_run X W env u) (by rw [heq]; exact hlt)).2.1 (by rw [heq]; exact hk)
    have htl0 : (run M X W env u).s.tl = 0#1 := by
      rcases inv_run X W env u with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, -, htl, -⟩ | ⟨h, -⟩
      all_goals first
        | exact htl
        | (rw [hsu] at h; exact absurd h (by decide))
    have h1 : gpos (run M X W env (u + 1)).s = gpos (run M X W env u).s + 1 :=
      gpos_write X W _ (env u) hsu htl0 hr
    have h2 := gpos_mono' X W env (by omega : u + 1 ≤ t0 + d)
    omega

/-! ## The bound -/

theorem reach (X W : Mat) (env : Nat → Choice) (d : Nat) (hb : BoundedFair d env) :
    ∀ g, g ≤ 88 → g ≤ gpos (run M X W env (S d g)).s
  | 0, _ => Nat.zero_le _
  | g + 1, hg => by
    have ih := reach X W env d hb g (by omega)
    show g + 1 ≤ gpos (run M X W env (S d g + cost d g)).s
    by_cases hgt : g + 1 ≤ gpos (run M X W env (S d g)).s
    · exact Nat.le_trans hgt (gpos_mono X W env _ _)
    have heq : gpos (run M X W env (S d g)).s = g := by omega
    have hinv := inv_run X W env (S d g)
    have hlt : gpos (run M X W env (S d g)).s < 88 := by omega
    by_cases hk : waitPos g
    · have hs := (state_of_pos X W _ hinv hlt).1 (by rw [heq]; exact hk)
      have := wait_window X W env d hb _ hs
      have hc : cost d g = d := by simp only [cost]; rw [if_pos hk]
      rw [hc]; omega
    by_cases hw : writePos g
    · have hs := (state_of_pos X W _ hinv hlt).2.1 (by rw [heq]; exact hw)
      have := write_window X W env d hb _ hs
      have hc : cost d g = d := by simp only [cost]; rw [if_neg hk, if_pos hw]
      rw [hc]; omega
    · have hc : cost d g = 1 := by simp only [cost]; rw [if_neg hk, if_neg hw]
      rw [hc]
      have hrun : run M X W env (S d g + 1) = step M X W (run M X W env (S d g)) (env (S d g)) := rfl
      rcases (state_of_pos X W _ hinv hlt).2.2 (by rw [heq]; exact hk) (by rw [heq]; exact hw) with
        hs | ⟨hs, hr0⟩
      · rw [hrun, gpos_issue X W _ _ hs]; omega
      · rw [hrun, gpos_mac X W _ _ hs hr0]; omega

theorem done_by (X W : Mat) (env : Nat → Choice) (d : Nat) (hb : BoundedFair d env) :
    DoneAt M X W env (S d 88) := by
  have h := reach X W env d hb 88 (Nat.le_refl _)
  have hinv := inv_run X W env (S d 88)
  have h4 : (run M X W env (S d 88)).s.state = 4#3 := by
    by_cases hn : (run M X W env (S d 88)).s.state = 4#3
    · exact hn
    · have := phi_lt X W _ hinv hn
      have := flags_lt (run M X W env (S d 88)).s
      simp only [phi] at *; omega
  show (out (run M X W env (S d 88)).s (inputs X W (run M X W env (S d 88)) (env (S d 88)))).done = 1#1
  rw [out_done, if_pos h4]

/-- Under `BoundedFair 20` the golden raises `done` by cycle 1000. -/
theorem golden_bounded : DoneWithin 20 1000 GoldenCircuit.machine :=
  fun X W env hb => ⟨S 20 88, by rw [S_20]; exact Nat.le_refl _, done_by X W env 20 hb⟩

/-- **The golden `accel_core` meets the C2 contract with the declared bound 1000.** -/
theorem golden_contract : Contract 1000 GoldenCircuit.machine := ⟨golden_correct, golden_bounded⟩

end AccelBoundedProof
