-- The starting point's proof, second half: the circuit `GoldenCircuit` in the 4 x 4 grid is four read lines per
-- memory and four write lines (RouterLines.lean), which gives the router contract with the windows 12 and 4.
import GoldenCircuit
import Spec
import RouterLines
import Std.Tactic.BVDecide

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open SpireSemantics Interface

/-! ## Part E. The circuit: what `GoldenCircuit` computes, register by register and port by port -/
namespace RouterProof
open RouterGrid GoldenCircuit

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

/-- A fact about the circuit's `next` or `out`: unfold the netlist and decide it by bit-blasting. -/
macro "circ" : tactic => `(tactic| (
  simp only [GoldenCircuit.out, GoldenCircuit.next, cmpEq_uu] at *
  try spire_unfold
  all_goals bv_decide))

def xcell (s : State) : Cell := ⟨s.x_n, s.x_f0, s.x_f1⟩
def wcell (s : State) : Cell := ⟨s.w_n, s.w_f0, s.w_f1⟩

theorem Cell.eq_of (a b : Cell) (h1 : a.n = b.n) (h2 : a.f0 = b.f0) (h3 : a.f1 = b.f1) : a = b := by
  cases a; cases b; simp only [Cell.mk.injEq]; exact ⟨h1, h2, h3⟩

/-- The write a router accepts and sends: the core's, in a slot cycle. -/
def takeOf (slot : Prop) [Decidable slot] (v : BitVec 1) (a : BitVec 4) (d : BitVec 44) :
    Option (BitVec 4 × BitVec 44) := if slot ∧ v = 1#1 then some (a, d) else none

theorem next_ph (s : State) (i : Inputs) : (next s i).ph = s.ph + 1#2 := by circ

theorem xcell_next (s : State) (i : Inputs) :
    xcell (next s i) = cellNext (decide (s.ph = 0#2)) (xcell s) i.c_rda_req i.c_rda_addr := by
  apply Cell.eq_of
  · show (next s i).x_n = _
    simp only [cellNext, xcell]; circ
  · show (next s i).x_f0 = _
    simp only [cellNext, xcell]; circ
  · show (next s i).x_f1 = _
    simp only [cellNext, xcell]; circ

theorem wcell_next (s : State) (i : Inputs) :
    wcell (next s i) = cellNext (decide (s.ph = 0#2)) (wcell s) i.c_rdw_req i.c_rdw_addr := by
  apply Cell.eq_of
  · show (next s i).w_n = _
    simp only [cellNext, wcell]; circ
  · show (next s i).w_f0 = _
    simp only [cellNext, wcell]; circ
  · show (next s i).w_f1 = _
    simp only [cellNext, wcell]; circ

end RouterProof

/-! ## Part F. The circuit's ports, in the terms of the lines -/
namespace RouterProof
open RouterGrid GoldenCircuit

theorem out_xq (s : State) (i : Inputs) :
    (⟨(out s i).xq_o_valid, (out s i).xq_o_hop, (out s i).xq_o_addr⟩ : Flit (BitVec 4)) =
      merge (sendOf (s.ph = 0#2) (xcell s)) ⟨i.xq_i_valid, i.xq_i_hop, i.xq_i_addr⟩ := by
  by_cases h : s.ph = 0#2 ∧ s.x_n ≠ 0#2
  · have h1 : (out s i).xq_o_valid = 1#1 := by circ
    have h2 : (out s i).xq_o_hop = 0#2 := by circ
    have h3 : (out s i).xq_o_addr = s.x_f0 := by circ
    have e : sendOf (s.ph = 0#2) (xcell s) = some s.x_f0 := if_pos h
    rw [e, h1, h2, h3]; rfl
  · have h1 : (out s i).xq_o_valid = i.xq_i_valid := by circ
    have h2 : (out s i).xq_o_hop = i.xq_i_hop + 1 := by circ
    have h3 : (out s i).xq_o_addr = i.xq_i_addr := by circ
    have e : sendOf (s.ph = 0#2) (xcell s) = none := if_neg h
    rw [e, h1, h2, h3]; rfl

theorem out_wq (s : State) (i : Inputs) :
    (⟨(out s i).wq_o_valid, (out s i).wq_o_hop, (out s i).wq_o_addr⟩ : Flit (BitVec 4)) =
      merge (sendOf (s.ph = 0#2) (wcell s)) ⟨i.wq_i_valid, i.wq_i_hop, i.wq_i_addr⟩ := by
  by_cases h : s.ph = 0#2 ∧ s.w_n ≠ 0#2
  · have h1 : (out s i).wq_o_valid = 1#1 := by circ
    have h2 : (out s i).wq_o_hop = 0#2 := by circ
    have h3 : (out s i).wq_o_addr = s.w_f0 := by circ
    have e : sendOf (s.ph = 0#2) (wcell s) = some s.w_f0 := if_pos h
    rw [e, h1, h2, h3]; rfl
  · have h1 : (out s i).wq_o_valid = i.wq_i_valid := by circ
    have h2 : (out s i).wq_o_hop = i.wq_i_hop + 1 := by circ
    have h3 : (out s i).wq_o_addr = i.wq_i_addr := by circ
    have e : sendOf (s.ph = 0#2) (wcell s) = none := if_neg h
    rw [e, h1, h2, h3]; rfl

theorem out_xr (s : State) (i : Inputs) :
    (⟨(out s i).xr_o_valid, (out s i).xr_o_hop, (out s i).xr_o_data⟩ : Flit (BitVec 16)) =
      fwd ⟨i.xr_i_valid, i.xr_i_hop, i.xr_i_data⟩ := by
  have h1 : (out s i).xr_o_valid = if i.xr_i_valid = 1#1 ∧ i.xr_i_hop ≠ 0#2 then 1#1 else 0#1 := by circ
  have h2 : (out s i).xr_o_hop = i.xr_i_hop - 1 := by circ
  have h3 : (out s i).xr_o_data = i.xr_i_data := rfl
  rw [h1, h2, h3]; rfl

theorem out_wr (s : State) (i : Inputs) :
    (⟨(out s i).wr_o_valid, (out s i).wr_o_hop, (out s i).wr_o_data⟩ : Flit (BitVec 16)) =
      fwd ⟨i.wr_i_valid, i.wr_i_hop, i.wr_i_data⟩ := by
  have h1 : (out s i).wr_o_valid = if i.wr_i_valid = 1#1 ∧ i.wr_i_hop ≠ 0#2 then 1#1 else 0#1 := by circ
  have h2 : (out s i).wr_o_hop = i.wr_i_hop - 1 := by circ
  have h3 : (out s i).wr_o_data = i.wr_i_data := rfl
  rw [h1, h2, h3]; rfl

theorem out_yw (s : State) (i : Inputs) :
    (⟨(out s i).yw_o_valid, (out s i).yw_o_hop, ((out s i).yw_o_addr, (out s i).yw_o_data)⟩ :
        Flit (BitVec 4 × BitVec 44)) =
      merge (takeOf (s.ph = 0#2) i.c_wr_valid i.c_wr_addr i.c_wr_data)
        ⟨i.yw_i_valid, i.yw_i_hop, (i.yw_i_addr, i.yw_i_data)⟩ := by
  by_cases h : s.ph = 0#2 ∧ i.c_wr_valid = 1#1
  · have h1 : (out s i).yw_o_valid = 1#1 := by circ
    have h2 : (out s i).yw_o_hop = 0#2 := by circ
    have h3 : (out s i).yw_o_addr = i.c_wr_addr := by circ
    have h4 : (out s i).yw_o_data = i.c_wr_data := by circ
    have e : takeOf (s.ph = 0#2) i.c_wr_valid i.c_wr_addr i.c_wr_data = some (i.c_wr_addr, i.c_wr_data) := if_pos h
    rw [e, h1, h2, h3, h4]; rfl
  · have h1 : (out s i).yw_o_valid = i.yw_i_valid := by circ
    have h2 : (out s i).yw_o_hop = i.yw_i_hop + 1 := by circ
    have h3 : (out s i).yw_o_addr = i.yw_i_addr := by circ
    have h4 : (out s i).yw_o_data = i.yw_i_data := by circ
    have e : takeOf (s.ph = 0#2) i.c_wr_valid i.c_wr_addr i.c_wr_data = none := if_neg h
    rw [e, h1, h2, h3, h4]; rfl

theorem out_rda_valid (s : State) (i : Inputs) :
    (out s i).c_rda_valid = if i.xr_i_valid = 1#1 ∧ i.xr_i_hop = 0#2 then 1#1 else 0#1 := by circ
theorem out_rdw_valid (s : State) (i : Inputs) :
    (out s i).c_rdw_valid = if i.wr_i_valid = 1#1 ∧ i.wr_i_hop = 0#2 then 1#1 else 0#1 := by circ
theorem out_rda_data (s : State) (i : Inputs) : (out s i).c_rda_data = i.xr_i_data := rfl
theorem out_rdw_data (s : State) (i : Inputs) : (out s i).c_rdw_data = i.wr_i_data := rfl
theorem out_wr_ready (s : State) (i : Inputs) : (out s i).c_wr_ready = if s.ph = 0#2 then 1#1 else 0#1 := by circ

theorem ite_one (p : Prop) [Decidable p] : (if p then 1#1 else 0#1) = 1#1 ↔ p := by
  by_cases h : p
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]; exact ⟨fun x => absurd x (by decide), fun x => absurd x h⟩

end RouterProof

/-! ## Part G. The grid, cycle by cycle -/
namespace RouterProof
open RouterGrid GoldenCircuit

/-- A line's links, with the open end beyond the last router. -/
def pad {α : Type} (f : Nat → Flit α) (z : Flit α) (j : Nat) : Flit α := if j < 4 then f j else z
theorem pad_lt {α : Type} {f : Nat → Flit α} {z : Flit α} {j : Nat} (h : j < 4) : pad f z j = f j := if_pos h
theorem pad_ge {α : Type} {f : Nat → Flit α} {z : Flit α} {j : Nat} (h : ¬ j < 4) : pad f z j = z := if_neg h

def zq : Flit (BitVec 4) := ⟨0, 0, 0⟩
def zy : Flit (BitVec 4 × BitVec 44) := ⟨0, 0, (0, 0)⟩

theorem ite_iff {α : Type} {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (a b : α) :
    (if p then a else b) = (if q then a else b) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun x => hp (h.mpr x))]

theorem sendOf_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (c : Cell) : sendOf p c = sendOf q c :=
  ite_iff (and_congr h Iff.rfl) _ _

theorem takeOf_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (v : BitVec 1) (a : BitVec 4)
    (d : BitVec 44) : takeOf p v a d = takeOf q v a d := ite_iff (and_congr h Iff.rfl) _ _

theorem logOf_takeOf (slot : Prop) [Decidable slot] (v : BitVec 1) (a : BitVec 4) (d : BitVec 44) :
    logOf (takeOf slot v a d) = if slot ∧ v = 1#1 then [(a.toNat, d)] else [] := by
  by_cases h : slot ∧ v = 1#1
  · rw [show takeOf slot v a d = some (a, d) from if_pos h, if_pos h]; rfl
  · rw [show takeOf slot v a d = none from if_neg h, if_neg h]; rfl

theorem logOf_portEv (f : Flit (BitVec 4 × BitVec 44)) (k : Nat) :
    logOf (portEv f k) = if f.valid = 1#1 ∧ f.hop.toNat = k then [(f.pay.1.toNat, f.pay.2)] else [] := by
  by_cases h : f.valid = 1#1 ∧ f.hop.toNat = k
  · rw [show portEv f k = some f.pay from if_pos h, if_pos h]; rfl
  · rw [show portEv f k = none from if_neg h, if_neg h]; rfl

theorem ph_zero (t : Nat) : BitVec.ofNat 2 t = 0#2 ↔ t % 4 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]; exact Iff.rfl

section
variable (xmem wmem : Mem) (env : Nat → Nat → Nat → CoreOut)

/-- The grid of starting-point routers at cycle `t`, and what router `(r, c)` reads and drives in that cycle. -/
abbrev G (t : Nat) : Grid State := run GoldenCircuit.machine xmem wmem env t
abbrev I (t r c : Nat) : Inputs := routerIn (G xmem wmem env t) (env t) r c
abbrev O (t r c : Nat) : Outputs := out ((G xmem wmem env t).s r c) (I xmem wmem env t r c)

theorem s_succ (t r c : Nat) :
    (G xmem wmem env (t + 1)).s r c = next ((G xmem wmem env t).s r c) (I xmem wmem env t r c) := rfl

/-- All routers count the same phase: the cycle number modulo 4. -/
theorem ph_eq (r c : Nat) : ∀ t, ((G xmem wmem env t).s r c).ph = BitVec.ofNat 2 t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [s_succ, next_ph, ih, BitVec.ofNat_add]

theorem slot_iff (t r c : Nat) : ((G xmem wmem env t).s r c).ph = 0#2 ↔ t % 4 = 0 := by
  rw [ph_eq]; exact ph_zero t

theorem rin_xq (t r c : Nat) :
    (⟨(I xmem wmem env t r c).xq_i_valid, (I xmem wmem env t r c).xq_i_hop, (I xmem wmem env t r c).xq_i_addr⟩ :
        Flit (BitVec 4)) = pad ((G xmem wmem env t).xq r) zq (c + 1) := rfl

theorem rin_wq (t r c : Nat) :
    (⟨(I xmem wmem env t r c).wq_i_valid, (I xmem wmem env t r c).wq_i_hop, (I xmem wmem env t r c).wq_i_addr⟩ :
        Flit (BitVec 4)) = pad (fun j => (G xmem wmem env t).wq j c) zq (r + 1) := rfl

theorem rin_xr (t r c : Nat) :
    (⟨(I xmem wmem env t r c).xr_i_valid, (I xmem wmem env t r c).xr_i_hop, (I xmem wmem env t r c).xr_i_data⟩ :
        Flit (BitVec 16)) = (G xmem wmem env t).xr r c := rfl

theorem rin_wr (t r c : Nat) :
    (⟨(I xmem wmem env t r c).wr_i_valid, (I xmem wmem env t r c).wr_i_hop, (I xmem wmem env t r c).wr_i_data⟩ :
        Flit (BitVec 16)) = (G xmem wmem env t).wr r c := rfl

theorem rin_yw (t r j : Nat) (hj : j < 4) :
    (⟨(I xmem wmem env t r (3 - j)).yw_i_valid, (I xmem wmem env t r (3 - j)).yw_i_hop,
        ((I xmem wmem env t r (3 - j)).yw_i_addr, (I xmem wmem env t r (3 - j)).yw_i_data)⟩ :
        Flit (BitVec 4 × BitVec 44)) = pad (fun j => (G xmem wmem env t).yw r (3 - j)) zy (j + 1) := by
  have e : (⟨(I xmem wmem env t r (3 - j)).yw_i_valid, (I xmem wmem env t r (3 - j)).yw_i_hop,
      ((I xmem wmem env t r (3 - j)).yw_i_addr, (I xmem wmem env t r (3 - j)).yw_i_data)⟩ :
      Flit (BitVec 4 × BitVec 44)) = (if 0 < 3 - j then (G xmem wmem env t).yw r (3 - j - 1) else zy) := rfl
  rw [e]
  by_cases h : j + 1 < 4
  · rw [pad_lt h, if_pos (by omega), show 3 - j - 1 = 3 - (j + 1) by omega]
  · rw [pad_ge h, if_neg (by omega)]

theorem rda_iff (t r c : Nat) : (O xmem wmem env t r c).c_rda_valid = 1#1 ↔
    ((G xmem wmem env t).xr r c).valid = 1#1 ∧ ((G xmem wmem env t).xr r c).hop = 0#2 := by
  rw [out_rda_valid]; exact ite_one _

theorem rdw_iff (t r c : Nat) : (O xmem wmem env t r c).c_rdw_valid = 1#1 ↔
    ((G xmem wmem env t).wr r c).valid = 1#1 ∧ ((G xmem wmem env t).wr r c).hop = 0#2 := by
  rw [out_rdw_valid]; exact ite_one _

theorem rdy_iff (t r c : Nat) : (O xmem wmem env t r c).c_wr_ready = 1#1 ↔ t % 4 = 0 := by
  rw [out_wr_ready]; exact (ite_one _).trans (slot_iff xmem wmem env t r c)

end
end RouterProof

/-! ## Part H. The grid's rows and columns are the lines of Parts C and D -/
namespace RouterProof
open RouterGrid GoldenCircuit

section
variable (xmem wmem : Mem) (env : Nat → Nat → Nat → CoreOut)

/-- Row `r` toward the X port: the tile at distance `k` is the one in column `k`. -/
def xChain (hc1 : KeepsC1 GoldenCircuit.machine xmem wmem env) (r : Nat) (hr : r < 4) : ReadChain where
  mem := fun k a => xmem r k a
  cell := fun t k => xcell ((G xmem wmem env t).s r k)
  req := fun t k => (env t r k).rda_req
  addr := fun t k => (env t r k).rda_addr
  lq := fun t j => pad ((G xmem wmem env t).xq r) zq j
  lr := fun t j => (G xmem wmem env t).xr r j
  q := fun t k => (G xmem wmem env t).qa r k
  cell0 := fun _ => rfl
  cellS := fun t k => by
    have h := xcell_next ((G xmem wmem env t).s r k) (I xmem wmem env t r k)
    have e : decide (((G xmem wmem env t).s r k).ph = 0#2) = decide (t % 4 = 0) :=
      decide_eq_decide.mpr (slot_iff xmem wmem env t r k)
    rw [e] at h
    exact h
  lq0 := fun j => by
    show (pad ((G xmem wmem env 0).xq r) zq j).valid = 0#1
    by_cases h : j < 4
    · rw [pad_lt h]; rfl
    · rw [pad_ge h]; rfl
  lqE := fun t => by
    show (pad ((G xmem wmem env t).xq r) zq 4).valid = 0#1
    rw [pad_ge (by decide)]; rfl
  lqS := fun t j hj => by
    have h := out_xq ((G xmem wmem env t).s r j) (I xmem wmem env t r j)
    rw [sendOf_congr (slot_iff xmem wmem env t r j), rin_xq] at h
    show pad ((G xmem wmem env (t + 1)).xq r) zq j = _
    rw [pad_lt hj]
    exact h
  lr0 := fun _ => rfl
  lrP := fun _ => rfl
  lrS := fun t j => by
    have h := out_xr ((G xmem wmem env t).s r j) (I xmem wmem env t r j)
    rw [rin_xr] at h
    exact h
  q0 := fun _ => rfl
  qS := fun t k => by
    show (if (O xmem wmem env t r k).c_rda_valid = 1#1 then ((G xmem wmem env t).qa r k).tail
      else (G xmem wmem env t).qa r k) ++ _ = _
    rw [ite_iff (rda_iff xmem wmem env t r k)]
  c1 := fun t k hk => (hc1 t r k hr hk).1

/-- Column `c` toward the W port: the tile at distance `k` is the one in row `k`. -/
def wChain (hc1 : KeepsC1 GoldenCircuit.machine xmem wmem env) (c : Nat) (hc : c < 4) : ReadChain where
  mem := fun k a => wmem k c a
  cell := fun t k => wcell ((G xmem wmem env t).s k c)
  req := fun t k => (env t k c).rdw_req
  addr := fun t k => (env t k c).rdw_addr
  lq := fun t j => pad (fun j => (G xmem wmem env t).wq j c) zq j
  lr := fun t j => (G xmem wmem env t).wr j c
  q := fun t k => (G xmem wmem env t).qw k c
  cell0 := fun _ => rfl
  cellS := fun t k => by
    have h := wcell_next ((G xmem wmem env t).s k c) (I xmem wmem env t k c)
    have e : decide (((G xmem wmem env t).s k c).ph = 0#2) = decide (t % 4 = 0) :=
      decide_eq_decide.mpr (slot_iff xmem wmem env t k c)
    rw [e] at h
    exact h
  lq0 := fun j => by
    show (pad (fun j => (G xmem wmem env 0).wq j c) zq j).valid = 0#1
    by_cases h : j < 4
    · rw [pad_lt h]; rfl
    · rw [pad_ge h]; rfl
  lqE := fun t => by
    show (pad (fun j => (G xmem wmem env t).wq j c) zq 4).valid = 0#1
    rw [pad_ge (by decide)]; rfl
  lqS := fun t j hj => by
    have h := out_wq ((G xmem wmem env t).s j c) (I xmem wmem env t j c)
    rw [sendOf_congr (slot_iff xmem wmem env t j c), rin_wq] at h
    show pad (fun j => (G xmem wmem env (t + 1)).wq j c) zq j = _
    rw [pad_lt hj]
    exact h
  lr0 := fun _ => rfl
  lrP := fun _ => rfl
  lrS := fun t j => by
    have h := out_wr ((G xmem wmem env t).s j c) (I xmem wmem env t j c)
    rw [rin_wr] at h
    exact h
  q0 := fun _ => rfl
  qS := fun t k => by
    show (if (O xmem wmem env t k c).c_rdw_valid = 1#1 then ((G xmem wmem env t).qw k c).tail
      else (G xmem wmem env t).qw k c) ++ _ = _
    rw [ite_iff (rdw_iff xmem wmem env t k c)]
  c1 := fun t k hk => (hc1 t k c hk hc).2

/-- Row `r` toward the Y port: the tile at distance `k` is the one in column `3 - k`. -/
def yChain (r : Nat) : WriteChain where
  take := fun t k => takeOf (t % 4 = 0) (env t r (3 - k)).wr_valid (env t r (3 - k)).wr_addr (env t r (3 - k)).wr_data
  link := fun t j => pad (fun j => (G xmem wmem env t).yw r (3 - j)) zy j
  acc := fun t k => (G xmem wmem env t).acc r (3 - k)
  del := fun t k => (G xmem wmem env t).del r (3 - k)
  slot := fun _ _ h => if_neg (fun x => h x.1)
  link0 := fun j => by
    show (pad (fun j => (G xmem wmem env 0).yw r (3 - j)) zy j).valid = 0#1
    by_cases h : j < 4
    · rw [pad_lt h]; rfl
    · rw [pad_ge h]; rfl
  linkE := fun t => by
    show (pad (fun j => (G xmem wmem env t).yw r (3 - j)) zy 4).valid = 0#1
    rw [pad_ge (by decide)]; rfl
  linkS := fun t j hj => by
    have h := out_yw ((G xmem wmem env t).s r (3 - j)) (I xmem wmem env t r (3 - j))
    rw [takeOf_congr (slot_iff xmem wmem env t r (3 - j)), rin_yw xmem wmem env t r j hj] at h
    show pad (fun j => (G xmem wmem env (t + 1)).yw r (3 - j)) zy j = _
    rw [pad_lt hj]
    exact h
  acc0 := fun _ => rfl
  del0 := fun _ => rfl
  accS := fun t k => by
    show (G xmem wmem env t).acc r (3 - k) ++ (if (env t r (3 - k)).wr_valid = 1#1 ∧
      (O xmem wmem env t r (3 - k)).c_wr_ready = 1#1 then [((env t r (3 - k)).wr_addr.toNat, (env t r (3 - k)).wr_data)]
      else []) = _
    rw [logOf_takeOf]
    exact congrArg _ (ite_iff ((and_congr Iff.rfl (rdy_iff xmem wmem env t r (3 - k))).trans And.comm) _ _)
  delS := fun t k hk => by
    show (G xmem wmem env t).del r (3 - k) ++ (if ((G xmem wmem env t).yw r 3).valid = 1#1 ∧
      ((G xmem wmem env t).yw r 3).hop.toNat + (3 - k) = 3 then
      [(((G xmem wmem env t).yw r 3).pay.1.toNat, ((G xmem wmem env t).yw r 3).pay.2)] else []) = _
    have e0 : pad (fun j => (G xmem wmem env t).yw r (3 - j)) zy 0 = (G xmem wmem env t).yw r 3 := rfl
    rw [logOf_portEv, e0]
    exact congrArg _ (ite_iff (and_congr Iff.rfl ⟨fun h => by omega, fun h => by omega⟩) _ _)

end
end RouterProof

/-! ## Part I. The contract -/
namespace RouterProof
open RouterGrid GoldenCircuit

theorem tile_ok (xmem wmem : Mem) (env : Nat → Nat → Nat → CoreOut)
    (hc1 : KeepsC1 GoldenCircuit.machine xmem wmem env) (r c : Nat) (hr : r < 4) (hc : c < 4) :
    TileOK 12 4 GoldenCircuit.machine xmem wmem env r c where
  rda_safe := fun t hv => (xChain xmem wmem env hc1 r hr).safe c hc t ((rda_iff xmem wmem env t r c).mp hv)
  rdw_safe := fun t hv => (wChain xmem wmem env hc1 c hc).safe r hr t ((rdw_iff xmem wmem env t r c).mp hv)
  rda_live := fun t => by
    obtain ⟨u, h1, h2, h3⟩ := (xChain xmem wmem env hc1 r hr).live c hc t
    exact ⟨u, h1, h2, h3.imp id (rda_iff xmem wmem env u r c).mpr⟩
  rdw_live := fun t => by
    obtain ⟨u, h1, h2, h3⟩ := (wChain xmem wmem env hc1 c hc).live r hr t
    exact ⟨u, h1, h2, h3.imp id (rdw_iff xmem wmem env u r c).mpr⟩
  wr_live := fun t =>
    ⟨4 * ((t + 3) / 4), by omega, by omega, (rdy_iff xmem wmem env _ r c).mpr (Nat.mul_mod_right 4 _)⟩
  wr_safe := fun t => by
    have h : (G xmem wmem env t).del r (3 - (3 - c)) <+: (G xmem wmem env t).acc r (3 - (3 - c)) :=
      (yChain xmem wmem env r).safe (3 - c) (by omega) t
    rw [show 3 - (3 - c) = c by omega] at h
    exact h
  wr_done := fun t => by
    have h : (G xmem wmem env t).acc r (3 - (3 - c)) <+: (G xmem wmem env (t + 4)).del r (3 - (3 - c)) :=
      (yChain xmem wmem env r).done (3 - c) (by omega) t
    rw [show 3 - (3 - c) = c by omega] at h
    exact h

/-- **The starting-point router keeps the grid contract**: every read is answered correctly and in order, a waiting
    read within 12 cycles, `wr_ready` comes within 12 cycles (in fact every 4th cycle), and every accepted write is
    stored in the Y memory within 4 cycles, for every traffic that keeps C1 and for all time. -/
theorem contract : RouterGrid.Contract 12 4 GoldenCircuit.machine :=
  fun xmem wmem env hc1 r c hr hc => tile_ok xmem wmem env hc1 r c hr hc

/-- The starting point keeps the slot's statement with the window 14 (which is within the slot's cap): the window 12 at
    its own ports, and the 2 cycles of the register stage. -/
theorem golden_contract : Spec.Correct 14 GoldenCircuit.machine :=
  ⟨by decide, contract.mono (by decide) (by decide)⟩

end RouterProof
