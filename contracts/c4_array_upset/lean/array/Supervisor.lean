-- The supervisor of a tile and the upset of its core, as one machine at the core's ports. Hand-written; imports the
-- core slot's spec, never a circuit.
import CoreSpec

open SpireSemantics CoreInterface AccelTask AccelCredit AccelBounded AccelUpset

/-! # A core under its supervisor, with or without one upset

The harness of the array with upsets has a supervisor next to every core (module `core_supervisor` of the testbench).
It watches the core's `err` and `done`. From the cycle in which either is high it hides the core's outputs from the
stage and holds the core in reset. After `err` it waits until the reads the core left outstanding are answered and
then releases the core, which runs again from reset; after `done` it keeps `done` high. It has no timer: the only
trigger is the core's own `err`.

`machine m flipBit up` is that pair as one machine over the core's ports, so everything proved for one core behind a
memory system (`AccelTask.run`) applies to it. `up` is the upset: `some (tf, k)` inverts register bit `k` of the core
at the start of cycle `tf`, counted from reset, and `none` is the fault-free pair.

From the core's contract C3 with the bound `B` (`AccelUpset.Contract`):

* `credit`: at most two requests per read channel are outstanding, in every environment and for every upset;
* `done_plain`: without an upset, `done` within `B` cycles when every channel is served within `d ≤ 20`;
* `done_upset`: with one upset, `done` within `2 * B + 2 * d + 2` cycles: the first run ends within `B`, the two
  outstanding reads per channel are answered within `2 * d`, two cycles pass at the supervisor, and the second run
  takes at most `B`.

In both cases the output memory holds `X · W` at the first cycle `done` is high. -/
namespace Supervisor

variable {σ : Type}

/-- The pair at the start of a cycle: the core's registers, the supervisor's mode (0 the core runs, 1 the supervisor
    waits for the outstanding reads, 2 done), its two counters of outstanding reads, and the cycle count since reset
    (not hardware: it only names the cycle of the upset). -/
structure State (σ : Type) where
  s : σ
  mode : Nat
  na : Nat
  nw : Nat
  clk : Nat

/-- No request, no write, no `err`; `done` as given. -/
def quiet (d : BitVec 1) : Outputs := ⟨0, 0, 0, 0, 0, 0, 0, d, 0⟩

/-- The core's registers in this cycle: the stored ones, with bit `k` inverted in the cycle of the upset. -/
def core (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) (q : State σ) : σ :=
  match up with
  | some (tf, k) => if q.clk = tf then flipBit q.s k else q.s
  | none => q.s

/-- What the stage sees: the core's outputs while it runs, nothing from the cycle in which it raises `err` or `done`
    (`err` first), and `done` from the cycle in which the core raises it without `err`. -/
def out (m : Machine Inputs Outputs σ) (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) (q : State σ) (i : Inputs) :
    Outputs :=
  if q.mode = 0 then
    (if (m.out (core flipBit up q) i).err = 1#1 then quiet 0#1
      else if (m.out (core flipBit up q) i).done = 1#1 then quiet 1#1 else m.out (core flipBit up q) i)
  else if q.mode = 2 then quiet 1#1 else quiet 0#1

/-- One clock edge. The core steps while it runs and is in reset otherwise. The supervisor leaves mode 0 with the
    core's `err` (to 1) or `done` (to 2), and returns from 1 to 0 when both counters are zero. The counters follow
    the responses the core sees and the requests the stage sees. -/
def next (m : Machine Inputs Outputs σ) (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) (q : State σ) (i : Inputs) :
    State σ :=
  { s := if q.mode = 0 then m.next (core flipBit up q) i else m.init,
    mode := if q.mode = 0 then
        (if (m.out (core flipBit up q) i).err = 1#1 then 1
         else if (m.out (core flipBit up q) i).done = 1#1 then 2 else 0)
      else if q.mode = 1 then (if q.na = 0 ∧ q.nw = 0 then 0 else 1) else 2,
    na := q.na - (if i.rda_valid = 1#1 then 1 else 0) + (if (out m flipBit up q i).rda_req = 1#1 then 1 else 0),
    nw := q.nw - (if i.rdw_valid = 1#1 then 1 else 0) + (if (out m flipBit up q i).rdw_req = 1#1 then 1 else 0),
    clk := q.clk + 1 }

/-- The core `m` under its supervisor, with the upset `up`. -/
def machine (m : Machine Inputs Outputs σ) (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) :
    Machine Inputs Outputs (State σ) :=
  { init := ⟨m.init, 0, 0, 0, 0⟩, next := next m flipBit up, out := out m flipBit up }

/-- Done in a first cycle `t ≤ T`, with `X · W` in the output memory then, when every channel is served within `d`. -/
def DoneBy {τ : Type} (T d : Nat) (mw : Machine Inputs Outputs τ) : Prop :=
  ∀ X W env, BoundedFair d env → ∃ t, t ≤ T ∧ DoneAt mw X W env t ∧ (∀ u, u < t → ¬ DoneAt mw X W env u) ∧
    ∀ a, a < 16 → (run mw X W env t).y a = some (yWord X W a)

/-! ## One cycle of the pair -/

variable {m : Machine Inputs Outputs σ} {flipBit : σ → Nat → σ} {up : Option (Nat × Nat)} {X W : Mat}

/-- The inputs of the single-core model depend on the outstanding reads and the choice only. -/
theorem inputs_congr {τ : Type} (X W : Mat) {v : World τ} {i : World σ} (c : Choice) (ha : v.qa = i.qa)
    (hw : v.qw = i.qw) : inputs X W v c = inputs X W i c := by
  simp only [inputs, ha, hw]

theorem core_cases (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) (q : State σ) :
    core flipBit up q = q.s ∨ ∃ k, up = some (q.clk, k) ∧ core flipBit up q = flipBit q.s k := by
  match up with
  | none => exact Or.inl rfl
  | some (tf, k) =>
    by_cases h : q.clk = tf
    · subst h; exact Or.inr ⟨k, rfl, by simp [core]⟩
    · exact Or.inl (by simp [core, h])

theorem core_ne {tf k : Nat} (h : up = some (tf, k)) (q : State σ) (hc : q.clk ≠ tf) : core flipBit up q = q.s := by
  subst h; simp [core, hc]

theorem core_none (q : State σ) : core flipBit none q = q.s := rfl

/-- The pair (`v`, with the core's registers of this cycle `cs`) runs and agrees with the world `i` of the core alone:
    the registers, the outstanding reads, and every word of the output memory that `i` has written. -/
structure Al (cs : σ) (v : World (State σ)) (i : World σ) : Prop where
  mode : v.s.mode = 0
  s : cs = i.s
  qa : v.qa = i.qa
  qw : v.qw = i.qw
  y : ∀ a, i.y a = none ∨ v.y a = i.y a

/-- A cycle in which the core alone raises neither `done` nor `err`: the stage sees the core's outputs. -/
theorem out_run {v : World (State σ)} {i : World σ} {c : Choice} (h : Al (core flipBit up v.s) v i)
    (hd : ¬ (m.out i.s (inputs X W i c)).done = 1#1) (he : ¬ (m.out i.s (inputs X W i c)).err = 1#1) :
    out m flipBit up v.s (inputs X W v c) = m.out i.s (inputs X W i c) := by
  simp only [out, h.mode, h.s, inputs_congr X W c h.qa h.qw, if_true, if_neg he, if_neg hd]

/-- Two machines that drive the same outputs in a cycle, with the same outstanding reads: the same reads are
    outstanding after the clock edge, and the output memories still agree where the second has written. -/
theorem step_same {τ : Type} (mw : Machine Inputs Outputs τ) {v : World τ} {i : World σ} (c : Choice)
    (ha : v.qa = i.qa) (hw : v.qw = i.qw) (hy : ∀ a, i.y a = none ∨ v.y a = i.y a)
    (eo : mw.out v.s (inputs X W v c) = m.out i.s (inputs X W i c)) :
    (step mw X W v c).qa = (step m X W i c).qa ∧ (step mw X W v c).qw = (step m X W i c).qw ∧
      ∀ a, (step m X W i c).y a = none ∨ (step mw X W v c).y a = (step m X W i c).y a := by
  refine ⟨?_, ?_, fun a => ?_⟩
  · simp only [step, eo, ha]
  · simp only [step, eo, hw]
  · simp only [step, eo]
    by_cases p : (m.out i.s (inputs X W i c)).wr_valid = 1#1 ∧ c.rdy = true ∧
        a = (m.out i.s (inputs X W i c)).wr_addr.toNat
    · rw [if_pos p, if_pos p]; exact Or.inr rfl
    · rw [if_neg p, if_neg p]; exact hy a

/-- Such a cycle keeps the agreement. -/
theorem al_step {v : World (State σ)} {i : World σ} {c : Choice} (h : Al (core flipBit up v.s) v i)
    (hd : ¬ (m.out i.s (inputs X W i c)).done = 1#1) (he : ¬ (m.out i.s (inputs X W i c)).err = 1#1) :
    Al (step (machine m flipBit up) X W v c).s.s (step (machine m flipBit up) X W v c) (step m X W i c) := by
  have eo := out_run (m := m) (X := X) (W := W) h hd he
  have ei := inputs_congr X W c h.qa h.qw
  obtain ⟨qa, qw, y⟩ := step_same (machine m flipBit up) c h.qa h.qw h.y eo
  refine ⟨?_, ?_, qa, qw, y⟩
  · show (next m flipBit up v.s (inputs X W v c)).mode = 0
    simp only [next, h.mode, h.s, ei, if_true, if_neg he, if_neg hd]
  · show (next m flipBit up v.s (inputs X W v c)).s = m.next i.s (inputs X W i c)
    simp only [next, h.mode, h.s, ei, if_true]

/-- A cycle in which the core alone raises `err`: the stage sees nothing, and the supervisor waits from then on. -/
theorem out_err {v : World (State σ)} {i : World σ} {c : Choice} (h : Al (core flipBit up v.s) v i)
    (he : (m.out i.s (inputs X W i c)).err = 1#1) :
    out m flipBit up v.s (inputs X W v c) = quiet 0#1 ∧ (step (machine m flipBit up) X W v c).s.mode = 1 := by
  constructor
  · simp only [out, h.mode, h.s, inputs_congr X W c h.qa h.qw, if_true, if_pos he]
  · show (next m flipBit up v.s (inputs X W v c)).mode = 1
    simp only [next, h.mode, h.s, inputs_congr X W c h.qa h.qw, if_true, if_pos he]

/-- A cycle in which the core alone raises `done` without `err`: the stage sees `done`, from then on. -/
theorem out_done {v : World (State σ)} {i : World σ} {c : Choice} (h : Al (core flipBit up v.s) v i)
    (he : ¬ (m.out i.s (inputs X W i c)).err = 1#1) (hd : (m.out i.s (inputs X W i c)).done = 1#1) :
    out m flipBit up v.s (inputs X W v c) = quiet 1#1 ∧ (step (machine m flipBit up) X W v c).s.mode = 2 := by
  constructor
  · simp only [out, h.mode, h.s, inputs_congr X W c h.qa h.qw, if_true, if_neg he, if_pos hd]
  · show (next m flipBit up v.s (inputs X W v c)).mode = 2
    simp only [next, h.mode, h.s, inputs_congr X W c h.qa h.qw, if_true, if_neg he, if_pos hd]

/-- A cycle in which the supervisor waits: the stage sees nothing; the core is in reset, and the supervisor releases it
    exactly when both counters are zero. -/
theorem out_wait (m : Machine Inputs Outputs σ) (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) (X W : Mat)
    {v : World (State σ)} (c : Choice) (h : v.s.mode = 1) :
    out m flipBit up v.s (inputs X W v c) = quiet 0#1 ∧ (step (machine m flipBit up) X W v c).s.s = m.init ∧
      (step (machine m flipBit up) X W v c).s.mode = if v.s.na = 0 ∧ v.s.nw = 0 then 0 else 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [out, h]
  · show (next m flipBit up v.s (inputs X W v c)).s = m.init
    simp [next, h]
  · show (next m flipBit up v.s (inputs X W v c)).mode = _
    simp [next, h]

/-- The outstanding reads of a channel after a clock edge, counted. -/
theorem count_step (d : Bool) (q : List Nat) (p : Prop) [Decidable p] (x : Nat) :
    ((if deliver d q = true then q.tail else q) ++ (if p then [x] else [])).length =
      q.length - (if BitVec.ofBool (deliver d q) = 1#1 then 1 else 0) + (if p then 1 else 0) := by
  cases h : deliver d q <;> by_cases hp : p <;> simp [hp]

theorem step_len {τ : Type} (mw : Machine Inputs Outputs τ) (X W : Mat) (v : World τ) (c : Choice) :
    (step mw X W v c).qa.length = v.qa.length - (if (inputs X W v c).rda_valid = 1#1 then 1 else 0) +
        (if (mw.out v.s (inputs X W v c)).rda_req = 1#1 then 1 else 0) ∧
      (step mw X W v c).qw.length = v.qw.length - (if (inputs X W v c).rdw_valid = 1#1 then 1 else 0) +
        (if (mw.out v.s (inputs X W v c)).rdw_req = 1#1 then 1 else 0) :=
  ⟨count_step _ _ _ _, count_step _ _ _ _⟩

/-- A cycle in which the stage sees nothing: no new read is outstanding, and nothing is written. -/
theorem step_quiet {τ : Type} (mw : Machine Inputs Outputs τ) (X W : Mat) (v : World τ) (c : Choice) {b : BitVec 1}
    (eo : mw.out v.s (inputs X W v c) = quiet b) :
    (step mw X W v c).qa = (if deliver c.da v.qa = true then v.qa.tail else v.qa) ∧
      (step mw X W v c).qw = (if deliver c.dw v.qw = true then v.qw.tail else v.qw) ∧ (step mw X W v c).y = v.y := by
  refine ⟨?_, ?_, ?_⟩
  · simp [step, eo, quiet]
  · simp [step, eo, quiet]
  · funext a; simp [step, eo, quiet]

theorem tail_length (d : Bool) (q : List Nat) : (if deliver d q = true then q.tail else q).length ≤ q.length := by
  split
  · rw [List.length_tail]; omega
  · exact Nat.le_refl _

theorem tail_nil (d : Bool) : (if deliver d ([] : List Nat) = true then ([] : List Nat).tail else []) = [] := by
  split <;> rfl

/-! ## The run of the pair -/

/-- The cycle count is the cycle. -/
theorem clk_run (m : Machine Inputs Outputs σ) (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) (X W : Mat)
    (env : Nat → Choice) : ∀ t, (run (machine m flipBit up) X W env t).s.clk = t
  | 0 => rfl
  | t + 1 => by
    show (run (machine m flipBit up) X W env t).s.clk + 1 = t + 1
    rw [clk_run m flipBit up X W env t]

/-- The supervisor's counters are the numbers of outstanding reads. -/
theorem counters (m : Machine Inputs Outputs σ) (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) (X W : Mat)
    (env : Nat → Choice) : ∀ t, (run (machine m flipBit up) X W env t).s.na =
      (run (machine m flipBit up) X W env t).qa.length ∧
      (run (machine m flipBit up) X W env t).s.nw = (run (machine m flipBit up) X W env t).qw.length
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => by
    obtain ⟨a, b⟩ := counters m flipBit up X W env t
    have l := step_len (machine m flipBit up) X W (run (machine m flipBit up) X W env t) (env t)
    constructor
    · show _ = (step (machine m flipBit up) X W (run (machine m flipBit up) X W env t) (env t)).qa.length
      rw [l.1, ← a]; rfl
    · show _ = (step (machine m flipBit up) X W (run (machine m flipBit up) X W env t) (env t)).qw.length
      rw [l.2, ← b]; rfl

theorem quiet_len {τ : Type} (mw : Machine Inputs Outputs τ) (X W : Mat) (v : World τ) (c : Choice) {b : BitVec 1}
    (eo : mw.out v.s (inputs X W v c) = quiet b) :
    (step mw X W v c).qa.length ≤ v.qa.length ∧ (step mw X W v c).qw.length ≤ v.qw.length := by
  obtain ⟨a, w, _⟩ := step_quiet mw X W v c eo
  rw [a, w]; exact ⟨tail_length _ _, tail_length _ _⟩

/-- A cycle in which the core does not run: the stage sees no request and no write. -/
theorem out_idle (m : Machine Inputs Outputs σ) (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) (q : State σ)
    (i : Inputs) (h : q.mode ≠ 0) : ∃ b, out m flipBit up q i = quiet b := by
  by_cases h2 : q.mode = 2
  · exact ⟨1#1, by simp [out, h2]⟩
  · exact ⟨0#1, by simp [out, h, h2]⟩

/-- The core runs after a cycle in which it did not: the supervisor has released it, with both counters at zero. -/
theorem idle_release {v : World (State σ)} (c : Choice) (h : v.s.mode ≠ 0)
    (h0 : (step (machine m flipBit up) X W v c).s.mode = 0) :
    v.s.mode = 1 ∧ v.s.na = 0 ∧ v.s.nw = 0 ∧ (step (machine m flipBit up) X W v c).s.s = m.init := by
  have h0' : (next m flipBit up v.s (inputs X W v c)).mode = 0 := h0
  have hs : (next m flipBit up v.s (inputs X W v c)).s = m.init := by simp [next, h]
  by_cases h1 : v.s.mode = 1
  · simp [next, h1] at h0'
    exact ⟨h1, h0'.1, h0'.2, hs⟩
  · simp [next, h, h1] at h0'

/-- One cycle of a running pair that agrees with the core alone: the core alone stops, then the core no longer runs
    and no new read is outstanding; or it does not stop, and the agreement holds after the clock edge. -/
theorem al_cycle {v : World (State σ)} {i : World σ} (c : Choice) (h : Al (core flipBit up v.s) v i) :
    (((m.out i.s (inputs X W i c)).done = 1#1 ∨ (m.out i.s (inputs X W i c)).err = 1#1) ∧
      (step (machine m flipBit up) X W v c).s.mode ≠ 0 ∧
      (step (machine m flipBit up) X W v c).qa.length ≤ v.qa.length ∧
      (step (machine m flipBit up) X W v c).qw.length ≤ v.qw.length) ∨
    (¬ ((m.out i.s (inputs X W i c)).done = 1#1 ∨ (m.out i.s (inputs X W i c)).err = 1#1) ∧
      Al (step (machine m flipBit up) X W v c).s.s (step (machine m flipBit up) X W v c) (step m X W i c)) := by
  by_cases he : (m.out i.s (inputs X W i c)).err = 1#1
  · obtain ⟨eo, md⟩ := out_err (m := m) (X := X) (W := W) h he
    obtain ⟨qa, qw⟩ := quiet_len (machine m flipBit up) X W v c eo
    exact Or.inl ⟨Or.inr he, by rw [md]; decide, qa, qw⟩
  · by_cases hd : (m.out i.s (inputs X W i c)).done = 1#1
    · obtain ⟨eo, md⟩ := out_done (m := m) (X := X) (W := W) h he hd
      obtain ⟨qa, qw⟩ := quiet_len (machine m flipBit up) X W v c eo
      exact Or.inl ⟨Or.inl hd, by rw [md]; decide, qa, qw⟩
    · exact Or.inr ⟨fun x => x.elim hd he, al_step h hd he⟩

/-! ## C1 of the pair, in every environment

The pair restarts the core, so a run of the pair is a sequence of runs of the core alone, each from reset under the
rest of the environment, and at most one of them has the upset. The invariant names the run the pair is in. -/

/-- The cycle `t` of the pair is cycle `u` of a fault-free run of the core that started in cycle `s`, or cycle `j ≥ 1`
    after the upset in cycle `t'` of such a run. -/
def Seg (m : Machine Inputs Outputs σ) (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) (X W : Mat)
    (env : Nat → Choice) (t : Nat) : Prop :=
  (∃ s u, t = s + u ∧ Running m X W (fun x => env (s + x)) u ∧
    Al (run (machine m flipBit up) X W env t).s.s (run (machine m flipBit up) X W env t)
      (run m X W (fun x => env (s + x)) u)) ∨
  (∃ s t' j k, t = s + (t' + j) ∧ 0 < j ∧ up = some (s + t', k) ∧ Running m X W (fun x => env (s + x)) t' ∧
    (∀ i, i < j → ¬ StopsAt m X W (fun x => env (s + (t' + x))) (upset m flipBit X W (fun x => env (s + x)) t' k) i) ∧
    Al (run (machine m flipBit up) X W env t).s.s (run (machine m flipBit up) X W env t)
      (runFrom m X W (fun x => env (s + (t' + x))) (upset m flipBit X W (fun x => env (s + x)) t' k) j))

theorem credit_inv {B n : Nat} (hc : AccelUpset.Contract B m n flipBit) (hup : ∀ tf k, up = some (tf, k) → k < n)
    (X W : Mat) (env : Nat → Choice) : ∀ t, (run (machine m flipBit up) X W env t).qa.length ≤ 2 ∧
      (run (machine m flipBit up) X W env t).qw.length ≤ 2 ∧
      ((run (machine m flipBit up) X W env t).s.mode = 0 → Seg m flipBit up X W env t)
  | 0 => ⟨Nat.zero_le 2, Nat.zero_le 2, fun _ => Or.inl ⟨0, 0, rfl, fun u hu => absurd hu (Nat.not_lt_zero u),
      rfl, rfl, rfl, rfl, fun _ => Or.inl rfl⟩⟩
  | t + 1 => by
    obtain ⟨la, lw, seg⟩ := credit_inv hc hup X W env t
    by_cases h0 : (run (machine m flipBit up) X W env t).s.mode = 0
    · rcases seg h0 with ⟨s, u, rfl, hrun, al⟩ | ⟨s, t', j, k, rfl, hj, hk, hrun, hns, al⟩
      · rcases core_cases flipBit up (run (machine m flipBit up) X W env (s + u)).s with e | ⟨k, hk, e⟩
        · -- no upset in this cycle
          rcases al_cycle (m := m) (X := X) (W := W) (env (s + u)) (e ▸ al) with ⟨_, hm, qa, qw⟩ | ⟨hns, al'⟩
          · exact ⟨Nat.le_trans qa la, Nat.le_trans qw lw, fun h => absurd h hm⟩
          · have c1 := hc.2.2.1 X W (fun x => env (s + x)) (u + 1)
            refine ⟨al'.qa ▸ c1.1, al'.qw ▸ c1.2, fun _ => Or.inl ⟨s, u + 1, rfl, fun x hx => ?_, al'⟩⟩
            by_cases hxu : x < u
            · exact hrun x hxu
            · have ex : x = u := by omega
              subst ex; exact ⟨fun h => hns (Or.inl h), fun h => hns (Or.inr h)⟩
        · -- the upset
          rw [clk_run] at hk
          have al0 : Al (core flipBit up (run (machine m flipBit up) X W env (s + u)).s)
              (run (machine m flipBit up) X W env (s + u)) (upset m flipBit X W (fun x => env (s + x)) u k) :=
            ⟨al.mode, e.trans (congrArg (fun z => flipBit z k) al.s), al.qa, al.qw, al.y⟩
          rcases al_cycle (m := m) (X := X) (W := W) (env (s + u)) al0 with ⟨_, hm, qa, qw⟩ | ⟨hns, al'⟩
          · exact ⟨Nat.le_trans qa la, Nat.le_trans qw lw, fun h => absurd h hm⟩
          · have first : ∀ i, i < 1 → ¬ StopsAt m X W (fun x => env (s + (u + x)))
                (upset m flipBit X W (fun x => env (s + x)) u k) i := fun i hi => by
              have ei : i = 0 := by omega
              subst ei; exact hns
            have c1 := hc.2.2.2.2.2.1 X W (fun x => env (s + x)) u k (hup _ _ hk) hrun 1 first
            exact ⟨al'.qa ▸ c1.1, al'.qw ▸ c1.2, fun _ => Or.inr ⟨s, u, 1, k, rfl, Nat.one_pos, hk, hrun, first, al'⟩⟩
      · -- after the upset
        have e : core flipBit up (run (machine m flipBit up) X W env (s + (t' + j))).s =
            (run (machine m flipBit up) X W env (s + (t' + j))).s.s :=
          core_ne hk _ (by rw [clk_run]; omega)
        rcases al_cycle (m := m) (X := X) (W := W) (env (s + (t' + j))) (e ▸ al) with ⟨_, hm, qa, qw⟩ | ⟨hns', al'⟩
        · exact ⟨Nat.le_trans qa la, Nat.le_trans qw lw, fun h => absurd h hm⟩
        · have first : ∀ i, i < j + 1 → ¬ StopsAt m X W (fun x => env (s + (t' + x)))
              (upset m flipBit X W (fun x => env (s + x)) t' k) i := fun i hi => by
            by_cases hij : i < j
            · exact hns i hij
            · have ei : i = j := by omega
              subst ei; exact hns'
          have c1 := hc.2.2.2.2.2.1 X W (fun x => env (s + x)) t' k (hup _ _ hk) hrun (j + 1) first
          exact ⟨al'.qa ▸ c1.1, al'.qw ▸ c1.2,
            fun _ => Or.inr ⟨s, t', j + 1, k, rfl, Nat.succ_pos j, hk, hrun, first, al'⟩⟩
    · -- the core does not run
      obtain ⟨b, eo⟩ := out_idle m flipBit up (run (machine m flipBit up) X W env t).s
        (inputs X W (run (machine m flipBit up) X W env t) (env t)) h0
      obtain ⟨qa, qw⟩ := quiet_len (machine m flipBit up) X W (run (machine m flipBit up) X W env t) (env t) eo
      refine ⟨Nat.le_trans qa la, Nat.le_trans qw lw, fun h => ?_⟩
      obtain ⟨_, na, nw, hs⟩ := idle_release (m := m) (X := X) (W := W) (env t) h0 h
      obtain ⟨ca, cw⟩ := counters m flipBit up X W env t
      obtain ⟨sa, sw, _⟩ := step_quiet (machine m flipBit up) X W (run (machine m flipBit up) X W env t) (env t) eo
      rw [List.eq_nil_of_length_eq_zero (ca.symm.trans na)] at sa
      rw [List.eq_nil_of_length_eq_zero (cw.symm.trans nw)] at sw
      exact Or.inl ⟨t + 1, 0, rfl, fun u hu => absurd hu (Nat.not_lt_zero u), h, hs, sa.trans (tail_nil _),
        sw.trans (tail_nil _), fun _ => Or.inl rfl⟩

/-- **C1 of the pair.** At most two requests per read channel are outstanding, in every environment, with or without
    an upset: while the core runs by the core's own C1 and its C1 after an upset, and the supervisor issues none. -/
theorem credit {B n : Nat} (hc : AccelUpset.Contract B m n flipBit) (hup : ∀ tf k, up = some (tf, k) → k < n) :
    CreditLimit 2 (machine m flipBit up) :=
  fun X W env t => ⟨(credit_inv hc hup X W env t).1, (credit_inv hc hup X W env t).2.1⟩

/-! ## The runs of the core inside the run of the pair -/

theorem bf_mono {d d' : Nat} {env : Nat → Choice} (h : BoundedFair d env) (hd : d ≤ d') : BoundedFair d' env := by
  intro t
  obtain ⟨⟨u, a, b, c⟩, ⟨u', a', b', c'⟩, ⟨u'', a'', b'', c''⟩⟩ := h t
  exact ⟨⟨u, a, by omega, c⟩, ⟨u', a', by omega, c'⟩, ⟨u'', a'', by omega, c''⟩⟩

theorem bf_shift {d : Nat} {env : Nat → Choice} (h : BoundedFair d env) (s : Nat) :
    BoundedFair d (fun x => env (s + x)) := by
  intro t
  obtain ⟨⟨u, a, b, c⟩, ⟨u', a', b', c'⟩, ⟨u'', a'', b'', c''⟩⟩ := h (s + t)
  have e : s + (u - s) = u := by omega
  have e' : s + (u' - s) = u' := by omega
  have e'' : s + (u'' - s) = u'' := by omega
  refine ⟨⟨u - s, by omega, by omega, ?_⟩, ⟨u' - s, by omega, by omega, ?_⟩, ⟨u'' - s, by omega, by omega, ?_⟩⟩
  · show (env (s + (u - s))).da = true
    rw [e]; exact c
  · show (env (s + (u' - s))).dw = true
    rw [e']; exact c'
  · show (env (s + (u'' - s))).rdy = true
    rw [e'']; exact c''

/-- A property that holds in some cycle holds in a first cycle. -/
theorem exists_first {P : Nat → Prop} : ∀ n, P n → ∃ t, t ≤ n ∧ P t ∧ ∀ u, u < t → ¬ P u := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases h : ∃ u, u < n ∧ P u
    · obtain ⟨u, hu, pu⟩ := h
      obtain ⟨t, ht, pt, first⟩ := ih u hu pu
      exact ⟨t, by omega, pt, first⟩
    · exact ⟨n, Nat.le_refl n, hn, fun u hu pu => h ⟨u, hu, pu⟩⟩

/-- A fault-free run of the core that the pair starts in cycle `s`: as long as the core alone neither stops nor is
    upset, the pair agrees with it, and the stage sees no `done`. -/
theorem plain_follow (m : Machine Inputs Outputs σ) (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) (X W : Mat)
    (env : Nat → Choice) (s : Nat)
    (h0 : Al (run (machine m flipBit up) X W env s).s.s (run (machine m flipBit up) X W env s)
      (run m X W (fun x => env (s + x)) 0)) :
    ∀ u, (∀ x, x < u → core flipBit up (run (machine m flipBit up) X W env (s + x)).s =
        (run (machine m flipBit up) X W env (s + x)).s.s) →
      Running m X W (fun x => env (s + x)) u →
      Al (run (machine m flipBit up) X W env (s + u)).s.s (run (machine m flipBit up) X W env (s + u))
        (run m X W (fun x => env (s + x)) u) ∧
      ∀ x, x < u → ¬ DoneAt (machine m flipBit up) X W env (s + x)
  | 0, _, _ => ⟨h0, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  | u + 1, hno, hrun => by
    obtain ⟨al, nd⟩ := plain_follow m flipBit up X W env s h0 u (fun x hx => hno x (Nat.lt_succ_of_lt hx))
      (fun x hx => hrun x (Nat.lt_succ_of_lt hx))
    obtain ⟨hd, he⟩ := hrun u (Nat.lt_succ_self u)
    have al' : Al (core flipBit up (run (machine m flipBit up) X W env (s + u)).s)
        (run (machine m flipBit up) X W env (s + u)) (run m X W (fun x => env (s + x)) u) :=
      ⟨al.mode, (hno u (Nat.lt_succ_self u)).trans al.s, al.qa, al.qw, al.y⟩
    refine ⟨al_step (c := env (s + u)) al' hd he, fun x hx => ?_⟩
    by_cases hxu : x < u
    · exact nd x hxu
    · have ex : x = u := by omega
      subst ex
      intro h
      exact hd ((congrArg Outputs.done (out_run (c := env (s + x)) al' hd he)).symm.trans h)

/-- The run of the core after the upset in cycle `t'` of the run the pair started in cycle `s`: as long as the core
    alone does not stop, the pair agrees with it, and the stage sees no `done`. -/
theorem flip_follow (m : Machine Inputs Outputs σ) (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) (X W : Mat)
    (env : Nat → Choice) (s t' k : Nat) (hk : up = some (s + t', k))
    (h0 : Al (core flipBit up (run (machine m flipBit up) X W env (s + t')).s)
      (run (machine m flipBit up) X W env (s + t')) (upset m flipBit X W (fun x => env (s + x)) t' k)) :
    ∀ j, (∀ i, i < j → ¬ StopsAt m X W (fun x => env (s + (t' + x)))
        (upset m flipBit X W (fun x => env (s + x)) t' k) i) →
      Al (core flipBit up (run (machine m flipBit up) X W env (s + (t' + j))).s)
        (run (machine m flipBit up) X W env (s + (t' + j)))
        (runFrom m X W (fun x => env (s + (t' + x))) (upset m flipBit X W (fun x => env (s + x)) t' k) j) ∧
      ∀ i, i < j → ¬ DoneAt (machine m flipBit up) X W env (s + (t' + i))
  | 0, _ => ⟨h0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | j + 1, hns => by
    obtain ⟨al, nd⟩ := flip_follow m flipBit up X W env s t' k hk h0 j (fun i hi => hns i (Nat.lt_succ_of_lt hi))
    have ns := hns j (Nat.lt_succ_self j)
    have hd : ¬ (m.out (runFrom m X W (fun x => env (s + (t' + x)))
        (upset m flipBit X W (fun x => env (s + x)) t' k) j).s (inputs X W (runFrom m X W (fun x => env (s + (t' + x)))
        (upset m flipBit X W (fun x => env (s + x)) t' k) j) (env (s + (t' + j))))).done = 1#1 := fun h => ns (Or.inl h)
    have he : ¬ (m.out (runFrom m X W (fun x => env (s + (t' + x)))
        (upset m flipBit X W (fun x => env (s + x)) t' k) j).s (inputs X W (runFrom m X W (fun x => env (s + (t' + x)))
        (upset m flipBit X W (fun x => env (s + x)) t' k) j) (env (s + (t' + j))))).err = 1#1 := fun h => ns (Or.inr h)
    have al' := al_step (c := env (s + (t' + j))) al hd he
    have e : core flipBit up (run (machine m flipBit up) X W env (s + (t' + (j + 1)))).s =
        (run (machine m flipBit up) X W env (s + (t' + (j + 1)))).s.s :=
      core_ne hk _ (by rw [clk_run]; omega)
    refine ⟨⟨al'.mode, e.trans al'.s, al'.qa, al'.qw, al'.y⟩, fun i hi => ?_⟩
    by_cases hij : i < j
    · exact nd i hij
    · have ei : i = j := by omega
      subst ei
      intro h
      exact hd ((congrArg Outputs.done (out_run (c := env (s + (t' + i))) al hd he)).symm.trans h)

/-- Fault-free and served within 20, the core alone is done in a first cycle `t ≤ B`, without `err` until then. -/
theorem first_done {B n : Nat} (hc : AccelUpset.Contract B m n flipBit) (X W : Mat) {env : Nat → Choice}
    (hf : BoundedFair 20 env) : ∃ t, t ≤ B ∧ DoneAt m X W env t ∧ (∀ x, x < t → ¬ DoneAt m X W env x) ∧
      ∀ x, x ≤ t → ¬ ErrAt m X W env x := by
  obtain ⟨t1, ht1, d1, ne1⟩ := hc.2.2.2.1 X W env hf
  obtain ⟨t, ht, dt, first⟩ := exists_first (P := fun t => DoneAt m X W env t) t1 d1
  exact ⟨t, by omega, dt, first, fun x hx => ne1 x (by omega)⟩

/-- A fault-free run of the core that the pair starts in cycle `s` and that is done in its first cycle `t` without an
    upset: the stage sees `done` in cycle `s + t` and not before, and the output memory holds `X · W`. -/
theorem finish_at {B n : Nat} (hc : AccelUpset.Contract B m n flipBit) (up : Option (Nat × Nat)) (X W : Mat)
    (env : Nat → Choice) (s t : Nat)
    (h0 : Al (run (machine m flipBit up) X W env s).s.s (run (machine m flipBit up) X W env s)
      (run m X W (fun x => env (s + x)) 0))
    (dt : DoneAt m X W (fun x => env (s + x)) t) (first : ∀ x, x < t → ¬ DoneAt m X W (fun x => env (s + x)) x)
    (ne : ∀ x, x ≤ t → ¬ ErrAt m X W (fun x => env (s + x)) x)
    (hno : ∀ x, x ≤ t → core flipBit up (run (machine m flipBit up) X W env (s + x)).s =
      (run (machine m flipBit up) X W env (s + x)).s.s) :
    DoneAt (machine m flipBit up) X W env (s + t) ∧ (∀ x, x < t → ¬ DoneAt (machine m flipBit up) X W env (s + x)) ∧
      ∀ a, a < 16 → (run (machine m flipBit up) X W env (s + t)).y a = some (yWord X W a) := by
  obtain ⟨al, nd⟩ := plain_follow m flipBit up X W env s h0 t (fun x hx => hno x (Nat.le_of_lt hx))
    (fun x hx => ⟨first x hx, ne x (Nat.le_of_lt hx)⟩)
  have al' : Al (core flipBit up (run (machine m flipBit up) X W env (s + t)).s)
      (run (machine m flipBit up) X W env (s + t)) (run m X W (fun x => env (s + x)) t) :=
    ⟨al.mode, (hno t (Nat.le_refl t)).trans al.s, al.qa, al.qw, al.y⟩
  obtain ⟨eo, _⟩ := out_done (c := env (s + t)) al' (ne t (Nat.le_refl t)) dt
  refine ⟨(congrArg Outputs.done eo).trans rfl, nd, fun a ha => ?_⟩
  have y := hc.1 X W (fun x => env (s + x)) t dt first a ha
  rcases al.y a with h | h
  · rw [y] at h; exact absurd h (by simp)
  · rw [h, y]

/-! ## The wait of the supervisor -/

theorem tail_shrink (q : List Nat) : (if deliver true q = true then q.tail else q).length ≤ q.length - 1 := by
  cases q <;> simp [deliver]

/-- While the supervisor waits, no channel has more reads outstanding than before. -/
theorem wait_len (m : Machine Inputs Outputs σ) (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) (X W : Mat)
    (env : Nat → Choice) (a : Nat) : ∀ n, (∀ u, u < n → (run (machine m flipBit up) X W env (a + u)).s.mode = 1) →
      (run (machine m flipBit up) X W env (a + n)).qa.length ≤ (run (machine m flipBit up) X W env a).qa.length ∧
      (run (machine m flipBit up) X W env (a + n)).qw.length ≤ (run (machine m flipBit up) X W env a).qw.length
  | 0, _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | n + 1, h => by
    obtain ⟨ia, iw⟩ := wait_len m flipBit up X W env a n (fun u hu => h u (Nat.lt_succ_of_lt hu))
    obtain ⟨eo, _, _⟩ := out_wait m flipBit up X W (env (a + n)) (h n (Nat.lt_succ_self n))
    obtain ⟨la, lw⟩ := quiet_len (machine m flipBit up) X W _ (env (a + n)) eo
    exact ⟨Nat.le_trans la ia, Nat.le_trans lw iw⟩

/-- In `d` cycles of waiting, a memory that serves each channel once in every `d` cycles answers one outstanding read
    of each channel. -/
theorem wait_shrink (m : Machine Inputs Outputs σ) (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) (X W : Mat)
    {env : Nat → Choice} {d : Nat} (hf : BoundedFair d env) (a : Nat)
    (h : ∀ u, u < d → (run (machine m flipBit up) X W env (a + u)).s.mode = 1) :
    (run (machine m flipBit up) X W env (a + d)).qa.length ≤ (run (machine m flipBit up) X W env a).qa.length - 1 ∧
    (run (machine m flipBit up) X W env (a + d)).qw.length ≤ (run (machine m flipBit up) X W env a).qw.length - 1 := by
  obtain ⟨⟨ua, ha1, ha2, da⟩, ⟨uw, hw1, hw2, dw⟩, _⟩ := hf a
  constructor
  · have ex : ua = a + (ua - a) := by omega
    have l1 := (wait_len m flipBit up X W env a (ua - a) (fun u hu => h u (by omega))).1
    obtain ⟨eo, _, _⟩ := out_wait m flipBit up X W (env (a + (ua - a))) (h (ua - a) (by omega))
    obtain ⟨sa, _, _⟩ := step_quiet (machine m flipBit up) X W _ (env (a + (ua - a))) eo
    have da' : (env (a + (ua - a))).da = true := by rw [← ex]; exact da
    rw [da'] at sa
    have l2 : (run (machine m flipBit up) X W env (a + (ua - a) + 1)).qa.length ≤
        (run (machine m flipBit up) X W env (a + (ua - a))).qa.length - 1 := by
      show (step (machine m flipBit up) X W (run (machine m flipBit up) X W env (a + (ua - a)))
        (env (a + (ua - a)))).qa.length ≤ _
      rw [sa]; exact tail_shrink _
    have l3 := (wait_len m flipBit up X W env (a + (ua - a) + 1) (d - (ua - a + 1)) (fun u hu => by
      have := h (ua - a + 1 + u) (by omega)
      rwa [show a + (ua - a + 1 + u) = a + (ua - a) + 1 + u from by omega] at this)).1
    rw [show a + (ua - a) + 1 + (d - (ua - a + 1)) = a + d from by omega] at l3
    omega
  · have ex : uw = a + (uw - a) := by omega
    have l1 := (wait_len m flipBit up X W env a (uw - a) (fun u hu => h u (by omega))).2
    obtain ⟨eo, _, _⟩ := out_wait m flipBit up X W (env (a + (uw - a))) (h (uw - a) (by omega))
    obtain ⟨_, sw, _⟩ := step_quiet (machine m flipBit up) X W _ (env (a + (uw - a))) eo
    have dw' : (env (a + (uw - a))).dw = true := by rw [← ex]; exact dw
    rw [dw'] at sw
    have l2 : (run (machine m flipBit up) X W env (a + (uw - a) + 1)).qw.length ≤
        (run (machine m flipBit up) X W env (a + (uw - a))).qw.length - 1 := by
      show (step (machine m flipBit up) X W (run (machine m flipBit up) X W env (a + (uw - a)))
        (env (a + (uw - a)))).qw.length ≤ _
      rw [sw]; exact tail_shrink _
    have l3 := (wait_len m flipBit up X W env (a + (uw - a) + 1) (d - (uw - a + 1)) (fun u hu => by
      have := h (uw - a + 1 + u) (by omega)
      rwa [show a + (uw - a + 1 + u) = a + (uw - a) + 1 + u from by omega] at this)).2
    rw [show a + (uw - a) + 1 + (d - (uw - a + 1)) = a + d from by omega] at l3
    omega

/-- A wait that starts with at most 2 reads outstanding per channel reaches, within `2 · d` cycles, a cycle in which
    the supervisor still waits and no read is outstanding. -/
theorem drain (m : Machine Inputs Outputs σ) (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) (X W : Mat)
    {env : Nat → Choice} {d : Nat} (hf : BoundedFair d env) (t0 : Nat)
    (hm : (run (machine m flipBit up) X W env t0).s.mode = 1)
    (la : (run (machine m flipBit up) X W env t0).qa.length ≤ 2)
    (lw : (run (machine m flipBit up) X W env t0).qw.length ≤ 2) :
    ∃ x, x ≤ 2 * d ∧ (∀ u, u ≤ x → (run (machine m flipBit up) X W env (t0 + u)).s.mode = 1) ∧
      (run (machine m flipBit up) X W env (t0 + x)).qa = [] ∧
      (run (machine m flipBit up) X W env (t0 + x)).qw = [] := by
  by_cases h : ∀ u, u ≤ 2 * d → (run (machine m flipBit up) X W env (t0 + u)).s.mode = 1
  · have s1 := wait_shrink m flipBit up X W hf t0 (fun u hu => h u (by omega))
    have s2 := wait_shrink m flipBit up X W hf (t0 + d) (fun u hu => by
      have := h (d + u) (by omega)
      rwa [← Nat.add_assoc] at this)
    have e : t0 + 2 * d = t0 + d + d := by omega
    refine ⟨2 * d, Nat.le_refl _, h, ?_, ?_⟩
    · rw [e]; exact List.eq_nil_of_length_eq_zero (by omega)
    · rw [e]; exact List.eq_nil_of_length_eq_zero (by omega)
  · have h' : ∃ u, u ≤ 2 * d ∧ ¬ (run (machine m flipBit up) X W env (t0 + u)).s.mode = 1 :=
      Classical.byContradiction (fun hn => h (fun u hu => Classical.byContradiction (fun hm' => hn ⟨u, hu, hm'⟩)))
    obtain ⟨u, hu, nm⟩ := h'
    obtain ⟨x1, hx1, px, first⟩ :=
      exists_first (P := fun u => ¬ (run (machine m flipBit up) X W env (t0 + u)).s.mode = 1) u nm
    cases x1 with
    | zero => exact absurd hm px
    | succ x =>
      have mx : (run (machine m flipBit up) X W env (t0 + x)).s.mode = 1 :=
        Classical.byContradiction (fun hn => first x (Nat.lt_succ_self x) hn)
      obtain ⟨_, _, em⟩ := out_wait m flipBit up X W (env (t0 + x)) mx
      have z : (run (machine m flipBit up) X W env (t0 + x)).s.na = 0 ∧
          (run (machine m flipBit up) X W env (t0 + x)).s.nw = 0 := by
        apply Classical.byContradiction
        intro hn
        rw [if_neg hn] at em
        exact px em
      obtain ⟨ca, cw⟩ := counters m flipBit up X W env (t0 + x)
      exact ⟨x, by omega, fun u hu => Classical.byContradiction (fun hn => first u (by omega) hn),
        List.eq_nil_of_length_eq_zero (ca.symm.trans z.1), List.eq_nil_of_length_eq_zero (cw.symm.trans z.2)⟩

/-- The cycle after such a cycle: the core starts a new run from reset, under the rest of the environment. -/
theorem release (m : Machine Inputs Outputs σ) (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) (X W : Mat)
    (env ε : Nat → Choice) (tr : Nat) (hm : (run (machine m flipBit up) X W env tr).s.mode = 1)
    (qa : (run (machine m flipBit up) X W env tr).qa = []) (qw : (run (machine m flipBit up) X W env tr).qw = []) :
    Al (run (machine m flipBit up) X W env (tr + 1)).s.s (run (machine m flipBit up) X W env (tr + 1))
      (run m X W ε 0) := by
  obtain ⟨eo, es, em⟩ := out_wait m flipBit up X W (env tr) hm
  obtain ⟨ca, cw⟩ := counters m flipBit up X W env tr
  obtain ⟨sa, sw, _⟩ := step_quiet (machine m flipBit up) X W _ (env tr) eo
  rw [qa] at sa ca
  rw [qw] at sw cw
  rw [if_pos ⟨ca, cw⟩] at em
  exact ⟨em, es, sa.trans (tail_nil _), sw.trans (tail_nil _), fun _ => Or.inl rfl⟩

/-- A cycle in which the supervisor waits is not a cycle with `done`. -/
theorem wait_not_done (m : Machine Inputs Outputs σ) (flipBit : σ → Nat → σ) (up : Option (Nat × Nat)) (X W : Mat)
    (env : Nat → Choice) (t : Nat) (hm : (run (machine m flipBit up) X W env t).s.mode = 1) :
    ¬ DoneAt (machine m flipBit up) X W env t := by
  obtain ⟨eo, _, _⟩ := out_wait m flipBit up X W (env t) hm
  intro h
  exact absurd ((congrArg Outputs.done eo).symm.trans h) (by simp [quiet])

/-! ## The bound of the pair -/

theorem core_at {tf k : Nat} (q : State σ) (h : q.clk = tf) : core flipBit (some (tf, k)) q = flipBit q.s k := by
  simp [core, h]

theorem stop_cases {p q : Prop} (h : p ∨ q) : q ∨ (¬ q ∧ p) :=
  (Classical.em q).elim Or.inl (fun nq => Or.inr ⟨nq, h.resolve_right nq⟩)

/-- Without an upset, the pair is done within the core's bound. -/
theorem done_plain {B n d : Nat} (hc : AccelUpset.Contract B m n flipBit) (hd : d ≤ 20) :
    DoneBy B d (machine m flipBit none) := by
  intro X W env hf
  obtain ⟨t, ht, dt, first, ne⟩ := first_done hc X W (bf_shift (bf_mono hf hd) 0)
  obtain ⟨a, b, c⟩ := finish_at hc none X W env 0 t ⟨rfl, rfl, rfl, rfl, fun _ => Or.inl rfl⟩ dt first ne
    (fun _ _ => rfl)
  rw [Nat.zero_add] at a c
  exact ⟨t, ht, a, fun u hu => by have := b u hu; rwa [Nat.zero_add] at this, c⟩

/-- With one upset, in any cycle and of any register bit, the pair is done within twice the core's bound, the wait
    for the outstanding reads (`2 · d`) and the two cycles of the supervisor. -/
theorem done_upset {B n d tf k : Nat} (hc : AccelUpset.Contract B m n flipBit) (hd : d ≤ 20) (hk : k < n) :
    DoneBy (2 * B + 2 * d + 2) d (machine m flipBit (some (tf, k))) := by
  intro X W env hf
  have hf20 := bf_mono hf hd
  have hup : ∀ tf' k', some (tf, k) = some (tf', k') → k' < n := by
    intro tf' k' e; cases e; exact hk
  obtain ⟨t1, ht1, dt1, first1, ne1⟩ := first_done hc X W (bf_shift hf20 0)
  have h0 : Al (run (machine m flipBit (some (tf, k))) X W env 0).s.s
      (run (machine m flipBit (some (tf, k))) X W env 0) (run m X W (fun x => env (0 + x)) 0) :=
    ⟨rfl, rfl, rfl, rfl, fun _ => Or.inl rfl⟩
  by_cases hlt : t1 < tf
  · obtain ⟨a, b, c⟩ := finish_at hc (some (tf, k)) X W env 0 t1 h0 dt1 first1 ne1
      (fun x hx => core_ne (tf := tf) (k := k) rfl _ (by rw [clk_run]; omega))
    rw [Nat.zero_add] at a c
    exact ⟨t1, by omega, a, fun u hu => by have := b u hu; rwa [Nat.zero_add] at this, c⟩
  · have hrun : Running m X W (fun x => env (0 + x)) tf := fun u hu => ⟨first1 u (by omega), ne1 u (by omega)⟩
    obtain ⟨al, nd1⟩ := plain_follow m flipBit (some (tf, k)) X W env 0 h0 tf
      (fun x hx => core_ne (tf := tf) (k := k) rfl _ (by rw [clk_run]; omega)) hrun
    have ec : core flipBit (some (tf, k)) (run (machine m flipBit (some (tf, k))) X W env (0 + tf)).s =
        flipBit (run (machine m flipBit (some (tf, k))) X W env (0 + tf)).s.s k :=
      core_at _ (by rw [clk_run]; omega)
    have alu : Al (core flipBit (some (tf, k)) (run (machine m flipBit (some (tf, k))) X W env (0 + tf)).s)
        (run (machine m flipBit (some (tf, k))) X W env (0 + tf)) (upset m flipBit X W (fun x => env (0 + x)) tf k) :=
      ⟨al.mode, ec.trans (congrArg (fun s => flipBit s k) al.s), al.qa, al.qw, al.y⟩
    obtain ⟨j, hj, sj⟩ := hc.2.2.2.2.2.2 X W (fun x => env (0 + x)) tf k hk (bf_shift hf20 0) hrun
    obtain ⟨j0, hj0, s0, firstj⟩ := exists_first (P := fun j => StopsAt m X W (fun x => env (0 + (tf + x)))
      (upset m flipBit X W (fun x => env (0 + x)) tf k) j) j sj
    obtain ⟨alj, nd2⟩ := flip_follow m flipBit (some (tf, k)) X W env 0 tf k (by rw [Nat.zero_add]) alu j0 firstj
    have early : ∀ u, u < tf + j0 → ¬ DoneAt (machine m flipBit (some (tf, k))) X W env u := by
      intro u hu
      by_cases hu1 : u < tf
      · have := nd1 u hu1
        rwa [Nat.zero_add] at this
      · have := nd2 (u - tf) (by omega)
        rwa [show 0 + (tf + (u - tf)) = u from by omega] at this
    rcases stop_cases s0 with he | ⟨he, hdn⟩
    · obtain ⟨eo, md⟩ := out_err (c := env (0 + (tf + j0))) alj he
      have md' : (run (machine m flipBit (some (tf, k))) X W env (0 + (tf + j0) + 1)).s.mode = 1 := md
      obtain ⟨la, lw, _⟩ := credit_inv hc hup X W env (0 + (tf + j0) + 1)
      obtain ⟨x, hx, modes, qa, qw⟩ := drain m flipBit (some (tf, k)) X W hf (0 + (tf + j0) + 1) md' la lw
      have al2 := release m flipBit (some (tf, k)) X W env (fun y => env (0 + (tf + j0) + 1 + x + 1 + y))
        (0 + (tf + j0) + 1 + x) (modes x (Nat.le_refl x)) qa qw
      obtain ⟨t2, ht2, dt2, first2, ne2⟩ := first_done hc X W (bf_shift hf20 (0 + (tf + j0) + 1 + x + 1))
      obtain ⟨a, b, c⟩ := finish_at hc (some (tf, k)) X W env (0 + (tf + j0) + 1 + x + 1) t2 al2 dt2 first2 ne2
        (fun y hy => core_ne (tf := tf) (k := k) rfl _ (by rw [clk_run]; omega))
      refine ⟨0 + (tf + j0) + 1 + x + 1 + t2, by omega, a, fun u hu => ?_, c⟩
      by_cases hu2 : u < tf + j0
      · exact early u hu2
      · by_cases hu3 : u = tf + j0
        · intro h
          rw [show u = 0 + (tf + j0) from by omega] at h
          exact absurd ((congrArg Outputs.done eo).symm.trans h) (by simp [quiet])
        · by_cases hu4 : u ≤ tf + j0 + 1 + x
          · have := wait_not_done m flipBit (some (tf, k)) X W env (0 + (tf + j0) + 1 + (u - (tf + j0 + 1)))
              (modes _ (by omega))
            rwa [show 0 + (tf + j0) + 1 + (u - (tf + j0 + 1)) = u from by omega] at this
          · have := b (u - (tf + j0 + 1 + x + 1)) (by omega)
            rwa [show 0 + (tf + j0) + 1 + x + 1 + (u - (tf + j0 + 1 + x + 1)) = u from by omega] at this
    · obtain ⟨eo, _⟩ := out_done (c := env (0 + (tf + j0))) alj he hdn
      refine ⟨0 + (tf + j0), by omega, (congrArg Outputs.done eo).trans rfl, fun u hu => early u (by omega),
        fun a ha => ?_⟩
      rcases hc.2.2.2.2.1 X W (fun x => env (0 + x)) tf k hk hrun j0 s0 firstj with y | y
      · exact absurd y he
      · have ya := y a ha
        rcases alj.y a with h | h
        · rw [ya] at h; exact absurd h (by simp)
        · rw [h, ya]

/-- The bound of the pair: the core's bound `B` without an upset; with one, twice `B`, the wait for the outstanding
    reads `2 · d`, and the two cycles of the supervisor. -/
def bound (B d : Nat) : Option (Nat × Nat) → Nat
  | none => B
  | some _ => 2 * B + 2 * d + 2

/-- **The pair is done within its bound**, with or without an upset, when every channel is served within `d ≤ 20`. -/
theorem done_by {B n d : Nat} (hc : AccelUpset.Contract B m n flipBit) (hd : d ≤ 20)
    (hup : ∀ tf k, up = some (tf, k) → k < n) : DoneBy (bound B d up) d (machine m flipBit up) := by
  cases up with
  | none => exact done_plain hc hd
  | some p =>
    obtain ⟨tf, k⟩ := p
    exact done_upset hc hd (hup tf k rfl)

end Supervisor
