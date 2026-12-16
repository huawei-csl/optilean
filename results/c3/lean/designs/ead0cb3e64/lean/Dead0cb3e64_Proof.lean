import Spec
import GoldenCircuitProof
import Dead0cb3e64_Circuit
import Std.Tactic.BVDecide

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open SpireSemantics Interface

namespace PrioProof
open RouterGrid RouterProof Dead0cb3e64_Circuit

/-- A line toward a port with forward priority: a router sends its own flit only when nothing arrives from behind. -/
structure PChain (α : Type) where
  send : Nat → Nat → Option α
  link : Nat → Nat → Flit α
  free : ∀ t k p, send t k = some p → (link t (k + 1)).valid = 0#1
  init : ∀ j, (link 0 j).valid = 0#1
  last : ∀ t, (link t 4).valid = 0#1
  next : ∀ t j, j < 4 → link (t + 1) j = merge (send t j) (link t (j + 1))

variable {α β : Type}

/-- Every valid flit on a link was sent `hop + 1` cycles ago by the router `hop` places further out. -/
theorem PChain.back (ch : PChain α) : ∀ u j, j ≤ 4 → (ch.link u j).valid = 1#1 →
    ∃ t0, u = t0 + 1 + (ch.link u j).hop.toNat ∧ j + (ch.link u j).hop.toNat < 4 ∧
      ch.send t0 (j + (ch.link u j).hop.toNat) = some (ch.link u j).pay := by
  intro u
  induction u with
  | zero => intro j _ hv; rw [ch.init j] at hv; exact absurd hv (by decide)
  | succ u ih =>
    intro j hj hv
    by_cases h4 : j = 4
    · subst h4; rw [ch.last] at hv; exact absurd hv (by decide)
    · have hj' : j < 4 := by omega
      rw [ch.next u j hj'] at hv ⊢
      cases hs : ch.send u j with
      | some p => exact ⟨u, by simp [merge], by simp [merge]; omega, by simp [merge, hs]⟩
      | none =>
        rw [hs] at hv
        simp only [merge] at hv ⊢
        obtain ⟨t0, e, lt, s⟩ := ih (j + 1) (by omega) hv
        have hh := hop_succ (ch.link u (j + 1)).hop (by omega)
        refine ⟨t0, by omega, by omega, ?_⟩
        rw [hh, ← s]; congr 1; omega


theorem PChain.fwd (ch : PChain α) (t0 k : Nat) (p : α) (hk : k < 4) (hs : ch.send t0 k = some p) :
    ∀ h, h ≤ k → ch.link (t0 + 1 + h) (k - h) = ⟨1, BitVec.ofNat 2 h, p⟩ := by
  intro h
  induction h with
  | zero => intro _; rw [Nat.add_zero, Nat.sub_zero, ch.next t0 k hk, hs]; rfl
  | succ h ih =>
    intro hh
    have e1 : t0 + 1 + (h + 1) = (t0 + 1 + h) + 1 := by omega
    have e2 : k - h = (k - (h + 1)) + 1 := by omega
    have hl := ih (by omega)
    rw [e2] at hl
    have hnone : ch.send (t0 + 1 + h) (k - (h + 1)) = none := by
      cases hsd : ch.send (t0 + 1 + h) (k - (h + 1)) with
      | none => rfl
      | some p' =>
        have := ch.free _ _ _ hsd
        have hv : (ch.link (t0 + 1 + h) (k - (h + 1) + 1)).valid = 1#1 := by rw [hl]; rfl
        rw [hv] at this; exact absurd this (by decide)
    rw [e1, ch.next _ _ (by omega), hnone, hl]
    simp only [merge]
    have h3 : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases h3 with rfl | rfl | rfl <;> rfl

/-- **A line toward a port is a delay line**: the port sees in cycle `t + 1 + k` what the router at distance `k`
    sent in cycle `t`, with tag `k`. -/
theorem PChain.arrive (ch : PChain α) (t k : Nat) (hk : k < 4) :
    portEv (ch.link (t + 1 + k) 0) k = ch.send t k := by
  cases hs : ch.send t k with
  | some p =>
    have := ch.fwd t k p hk hs k (Nat.le_refl k)
    rw [Nat.sub_self] at this
    rw [this]; simp [portEv, hop_ofNat k hk]
  | none =>
    unfold portEv
    split
    · next hv =>
      obtain ⟨t0, e, -, s⟩ := ch.back (t + 1 + k) 0 (by omega) hv.1
      rw [hv.2] at e s
      have : t0 = t := by omega
      rw [this, Nat.zero_add, hs] at s; exact absurd s (by simp)
    · rfl

/-- Before cycle `k + 1` the port sees nothing of the tile at distance `k`. -/
theorem PChain.early (ch : PChain α) (u k : Nat) (hu : u ≤ k) : portEv (ch.link u 0) k = none := by
  unfold portEv
  split
  · next hv =>
    obtain ⟨t0, e, -, -⟩ := ch.back u 0 (by omega) hv.1
    omega
  · rfl


/-! ## The read cell: two waiting requests, stop and wait, forward priority -/

/-- The waiting requests of the shift-register cell: `f1` is the newest, `f0` the one before it when two wait. -/
def _root_.RouterProof.Cell.fifoX (c : Cell) : List Nat :=
  if c.n = 0#2 then [] else if c.n = 1#2 then [c.f1.toNat] else [c.f0.toNat, c.f1.toNat]

theorem fifoX_nil (c : Cell) : c.fifoX = [] ↔ c.n = 0#2 := by
  unfold Cell.fifoX; repeat' split
  all_goals simp_all

/-- The count of waiting requests, from the register `v` (bit 0: one waits, bit 1: two wait). -/
def decN (v : BitVec 2) : BitVec 2 := if v = 0#2 then 0#2 else if v = 1#2 then 1#2 else 2#2

/-- What the cell sends: when it may send, the oldest waiting request, or else the core's request of this cycle. -/
def sendB (slot : Prop) [Decidable slot] (c : Cell) (req : BitVec 1) (a : BitVec 4) : Option (BitVec 4) :=
  if slot then (if c.n ≠ 0#2 then some (if c.n = 1#2 then c.f1 else c.f0) else if req = 1#1 then some a else none)
  else none

def cellNextB (slot : Bool) (c : Cell) (req : BitVec 1) (a : BitVec 4) : Cell :=
  let x := c.n == 2#2 || (c.n != 0#2 && req == 1#1)
  let v1 := !slot && x
  let v0 := if slot then x else (c.n != 0#2 || req == 1#1)
  { n := if v1 then 2#2 else if v0 then 1#2 else 0#2,
    f0 := if req = 1#1 then c.f1 else c.f0,
    f1 := if req = 1#1 then a else c.f1 }

theorem cell_stepB (slot : Prop) [Decidable slot] (c : Cell) (req : BitVec 1) (a : BitVec 4) (hn : c.n ≠ 3#2)
    (hlen : (c.fifoX ++ (if req = 1#1 then [a.toNat] else [])).length ≤ 2) :
    c.fifoX ++ (if req = 1#1 then [a.toNat] else []) =
        ((sendB slot c req a).map BitVec.toNat).toList ++ (cellNextB (decide slot) c req a).fifoX ∧
      (cellNextB (decide slot) c req a).n ≠ 3#2 := by
  obtain ⟨n, f0, f1⟩ := c
  simp only at hn
  rcases n_cases n hn with rfl | rfl | rfl <;> rcases bv1_cases req with rfl | rfl <;> by_cases hs : slot <;>
    simp [Cell.fifoX, cellNextB, sendB, hs] at hlen ⊢

theorem cell_keepB (c : Cell) (req : BitVec 1) (a : BitVec 4) (h : c.n ≠ 0#2) : (cellNextB false c req a).n ≠ 0#2 := by
  obtain ⟨n, f0, f1⟩ := c
  simp only at h
  simp only [cellNextB]
  bv_decide

/-- The cell may send: none of its requests is on the way (or its response arrives now), and no flit comes from
    behind. -/
def sfB (b : BitVec 1) (rv : BitVec 1) (rh : BitVec 2) (ev : BitVec 1) : Bool :=
  (b == 0#1 || (rv == 1#1 && rh == 0#2)) && ev == 0#1

/-- The flag "a request of this tile is on the way". -/
def busyNext (sf : Bool) (n : BitVec 2) (req : BitVec 1) (rv : BitVec 1) (rh : BitVec 2) (b : BitVec 1) : BitVec 1 :=
  if sf && (n != 0#2 || req == 1#1) then 1#1 else if rv == 1#1 && rh == 0#2 then 0#1 else b

theorem sendB_ne_none (sf : Bool) (c : Cell) (req : BitVec 1) (a : BitVec 4) :
    sendB (sf = true) c req a ≠ none ↔ (sf = true ∧ (c.n ≠ 0#2 ∨ req = 1#1)) := by
  unfold sendB
  by_cases h1 : sf = true <;> by_cases h2 : c.n = 0#2 <;> by_cases h3 : req = 1#1 <;> simp [h1, h2, h3]

theorem sfB_free (b rv : BitVec 1) (rh : BitVec 2) (ev : BitVec 1) (h : sfB b rv rh ev = true) : ev = 0#1 := by
  simp only [sfB] at h; bv_decide
theorem sfB_ok (b rv : BitVec 1) (rh : BitVec 2) (ev : BitVec 1) (h : sfB b rv rh ev = true) :
    b = 0#1 ∨ (rv = 1#1 ∧ rh = 0#2) := by
  simp only [sfB] at h; bv_decide
theorem sfB_blocked (b rv : BitVec 1) (rh : BitVec 2) : sfB b rv rh 1#1 = false := by
  simp only [sfB]; bv_decide
theorem sfB_go (rv : BitVec 1) (rh : BitVec 2) : sfB 0#1 rv rh 0#1 = true := by
  simp only [sfB]; bv_decide

theorem busyNext_sent (sf : Bool) (n : BitVec 2) (req rv : BitVec 1) (rh : BitVec 2) (b : BitVec 1)
    (h1 : sf = true) (h2 : n ≠ 0#2 ∨ req = 1#1) : busyNext sf n req rv rh b = 1#1 := by
  simp only [busyNext]; bv_decide
theorem busyNext_keep (sf : Bool) (n : BitVec 2) (req rv : BitVec 1) (rh : BitVec 2) (b : BitVec 1)
    (h1 : b = 1#1) (h2 : ¬ (rv = 1#1 ∧ rh = 0#2)) : busyNext sf n req rv rh b = 1#1 := by
  simp only [busyNext]; bv_decide
theorem busyNext_src (sf : Bool) (n : BitVec 2) (req rv : BitVec 1) (rh : BitVec 2) (b : BitVec 1)
    (h : busyNext sf n req rv rh b = 1#1) :
    (sf = true ∧ (n ≠ 0#2 ∨ req = 1#1)) ∨ (b = 1#1 ∧ ¬ (rv = 1#1 ∧ rh = 0#2)) := by
  simp only [busyNext] at h; bv_decide
theorem busyNext_blocked (n : BitVec 2) (req rv : BitVec 1) (rh : BitVec 2) (b : BitVec 1) (h : b = 0#1) :
    busyNext false n req rv rh b = 0#1 := by
  simp only [busyNext]; bv_decide

/-- With a free link, a request that still waits after the cycle has one of the tile on the way. -/
theorem cell_J (c : Cell) (req : BitVec 1) (a : BitVec 4) (b rv : BitVec 1) (rh : BitVec 2)
    (hn : (cellNextB (sfB b rv rh 0#1) c req a).n ≠ 0#2) : busyNext (sfB b rv rh 0#1) c.n req rv rh b = 1#1 := by
  obtain ⟨n, f0, f1⟩ := c
  simp only [cellNextB, sfB] at hn
  simp only [busyNext, sfB]
  bv_decide

theorem first_free (P : Nat → Prop) : ∀ B, (∃ i, i ≤ B ∧ P i) → ∃ i, i ≤ B ∧ P i ∧ ∀ j, j < i → ¬ P j := by
  intro B
  induction B with
  | zero =>
    intro h
    obtain ⟨i, hi, hp⟩ := h
    have : i = 0 := by omega
    subst this
    exact ⟨0, hi, hp, fun j hj => absurd hj (by omega)⟩
  | succ B ih =>
    intro h
    obtain ⟨i, hi, hp⟩ := h
    by_cases h : ∃ i, i ≤ B ∧ P i
    · obtain ⟨i', a, b, c⟩ := ih h
      exact ⟨i', by omega, b, c⟩
    · have : i = B + 1 := by
        by_cases hib : i ≤ B
        · exact absurd ⟨i, hib, hp⟩ h
        · omega
      subst this
      exact ⟨B + 1, hi, hp, fun j hj hpj => h ⟨j, by omega, hpj⟩⟩

/-! ## A read line -/

structure ReadChainP where
  mem : Nat → Nat → BitVec 16
  cell : Nat → Nat → Cell
  busy : Nat → Nat → BitVec 1
  req : Nat → Nat → BitVec 1
  addr : Nat → Nat → BitVec 4
  lq : Nat → Nat → Flit (BitVec 4)
  lr : Nat → Nat → Flit (BitVec 16)
  q : Nat → Nat → List Nat
  cell0 : ∀ k, cell 0 k = ⟨0, 0, 0⟩
  busy0 : ∀ k, busy 0 k = 0#1
  cellS : ∀ t k, cell (t + 1) k =
    cellNextB (sfB (busy t k) (lr t k).valid (lr t k).hop (lq t (k + 1)).valid) (cell t k) (req t k) (addr t k)
  busyS : ∀ t k, busy (t + 1) k =
    busyNext (sfB (busy t k) (lr t k).valid (lr t k).hop (lq t (k + 1)).valid) (cell t k).n (req t k)
      (lr t k).valid (lr t k).hop (busy t k)
  lq0 : ∀ j, (lq 0 j).valid = 0#1
  lqE : ∀ t, (lq t 4).valid = 0#1
  lqS : ∀ t j, j < 4 → lq (t + 1) j =
    merge (sendB (sfB (busy t j) (lr t j).valid (lr t j).hop (lq t (j + 1)).valid = true) (cell t j) (req t j) (addr t j))
      (lq t (j + 1))
  lr0 : ∀ j, (lr 0 j).valid = 0#1
  lrP : ∀ t, lr (t + 1) 0 = ⟨(lq t 0).valid, (lq t 0).hop, mem (lq t 0).hop.toNat (lq t 0).pay.toNat⟩
  lrS : ∀ t j, lr (t + 1) (j + 1) = fwd (lr t j)
  q0 : ∀ k, q 0 k = []
  qS : ∀ t k, q (t + 1) k = (if (lr t k).valid = 1#1 ∧ (lr t k).hop = 0#2 then (q t k).tail else q t k) ++
    (if req t k = 1#1 then [(addr t k).toNat] else [])
  c1 : ∀ t k, k < 4 → (q t k).length ≤ 2

@[reducible] def ReadChainP.sf (ch : ReadChainP) (t k : Nat) : Bool :=
  sfB (ch.busy t k) (ch.lr t k).valid (ch.lr t k).hop (ch.lq t (k + 1)).valid

@[reducible] def ReadChainP.snd (ch : ReadChainP) (t k : Nat) : Option (BitVec 4) :=
  sendB (ch.sf t k = true) (ch.cell t k) (ch.req t k) (ch.addr t k)

theorem ReadChainP.snd_iff (ch : ReadChainP) (t k : Nat) :
    ch.snd t k ≠ none ↔ (ch.sf t k = true ∧ ((ch.cell t k).n ≠ 0#2 ∨ ch.req t k = 1#1)) := sendB_ne_none _ _ _ _

def ReadChainP.toP (ch : ReadChainP) : PChain (BitVec 4) :=
  { send := fun t k => ch.snd t k, link := ch.lq,
    free := fun t k p h => by
      have h' : ch.snd t k ≠ none := by rw [h]; simp
      exact sfB_free _ _ _ _ ((ch.snd_iff t k).mp h').1,
    init := ch.lq0, last := ch.lqE, next := ch.lqS }

def ReadChainP.toSplit (ch : ReadChainP) : SplitChain (BitVec 16) :=
  { resp := fun t => ⟨(ch.lq t 0).valid, (ch.lq t 0).hop, ch.mem (ch.lq t 0).hop.toNat (ch.lq t 0).pay.toNat⟩,
    link := ch.lr, init := ch.lr0, port := ch.lrP, next := ch.lrS }

/-- The request whose response reaches the tile at distance `k` in cycle `u`: what it sent `2k + 2` cycles before. -/
def ReadChainP.arr (ch : ReadChainP) (u k : Nat) : Option (BitVec 4) :=
  if 2 * k + 2 ≤ u then ch.snd (u - (2 * k + 2)) k else none

/-- **The round trip is a delay line of `2k + 2` cycles**, and the response carries the word at the address sent. -/
theorem ReadChainP.rd_event (ch : ReadChainP) (u k : Nat) (hk : k < 4) :
    tileEv (ch.lr u k) = (ch.arr u k).map (fun a => ch.mem k a.toNat) := by
  by_cases h1 : u ≤ k
  · have hv : (ch.lr u k).valid = 0#1 := ch.toSplit.early u k h1
    have : ¬ (2 * k + 2 ≤ u) := by omega
    simp [tileEv, ReadChainP.arr, hv, this]
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 + k := ⟨u - 1 - k, by omega⟩
    have e : tileEv (ch.lr (v + 1 + k) k) = portEv (ch.toSplit.resp v) k := ch.toSplit.arrive v k
    have e2 : portEv (ch.toSplit.resp v) k = (portEv (ch.lq v 0) k).map (fun a => ch.mem k a.toNat) :=
      portEv_map (ch.lq v 0) (fun h a => ch.mem h a.toNat) k
    rw [e, e2]
    by_cases h2 : v ≤ k
    · have : portEv (ch.lq v 0) k = none := ch.toP.early v k h2
      have h3 : ¬ (2 * k + 2 ≤ v + 1 + k) := by omega
      simp [this, ReadChainP.arr, h3]
    · obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 + k := ⟨v - 1 - k, by omega⟩
      have : portEv (ch.lq (w + 1 + k) 0) k = ch.snd w k := ch.toP.arrive w k hk
      have h3 : w + 1 + k + 1 + k - (2 * k + 2) = w := by omega
      rw [this, ReadChainP.arr, if_pos (by omega), h3]

def ReadChainP.arrN (ch : ReadChainP) (k u : Nat) : Option Nat := (ch.arr u k).map BitVec.toNat

/-- The requests of a tile that are on their way: the responses due in the next `2k + 2` cycles, in that order. -/
def ReadChainP.infl (ch : ReadChainP) (t k : Nat) : List Nat := (List.range' t (2 * k + 2)).filterMap (ch.arrN k)

def ReadChainP.rest (ch : ReadChainP) (t k : Nat) : List Nat := (List.range' (t + 1) (2 * k + 1)).filterMap (ch.arrN k)

theorem ReadChainP.infl_head (ch : ReadChainP) (t k : Nat) : ch.infl t k = (ch.arrN k t).toList ++ ch.rest t k := by
  unfold ReadChainP.infl ReadChainP.rest
  rw [show 2 * k + 2 = (2 * k + 1) + 1 from rfl, List.range'_succ, List.filterMap_cons]
  cases ch.arrN k t <;> simp

theorem ReadChainP.infl_next (ch : ReadChainP) (t k : Nat) :
    ch.infl (t + 1) k = ch.rest t k ++ ((ch.snd t k).map BitVec.toNat).toList := by
  unfold ReadChainP.infl ReadChainP.rest
  rw [show 2 * k + 2 = (2 * k + 1) + 1 from rfl, List.range'_concat, List.filterMap_append]
  congr 1
  have h1 : 2 * k + 2 ≤ t + 1 + 1 * (2 * k + 1) := by omega
  have h2 : t + 1 + 1 * (2 * k + 1) - (2 * k + 2) = t := by omega
  rw [List.filterMap_cons, List.filterMap_nil]
  simp only [ReadChainP.arrN, ReadChainP.arr]
  rw [if_pos h1, h2]
  cases ch.snd t k <;> rfl

/-- **Matching**: a tile's outstanding reads are its requests on the way, then its waiting requests. -/
theorem ReadChainP.inv (ch : ReadChainP) (k : Nat) (hk : k < 4) :
    ∀ t, ch.q t k = ch.infl t k ++ (ch.cell t k).fifoX ∧ (ch.cell t k).n ≠ 3#2 := by
  intro t
  induction t with
  | zero =>
    rw [ch.q0, ch.cell0]
    refine ⟨?_, by decide⟩
    have : ch.infl 0 k = [] := by
      unfold ReadChainP.infl
      rw [List.filterMap_eq_nil_iff]
      intro u hu
      have := List.mem_range'_1.mp hu
      have h3 : ¬ (2 * k + 2 ≤ u) := by omega
      simp [ReadChainP.arrN, ReadChainP.arr, h3]
    rw [this]; rfl
  | succ t ih =>
    obtain ⟨hq, hn⟩ := ih
    have ev := ch.rd_event t k hk
    have pop : (if (ch.lr t k).valid = 1#1 ∧ (ch.lr t k).hop = 0#2 then (ch.q t k).tail else ch.q t k) =
        ch.rest t k ++ (ch.cell t k).fifoX := by
      rw [hq, ch.infl_head]
      unfold tileEv at ev
      cases ha : ch.arr t k with
      | none =>
        rw [ha] at ev
        have c : ¬ ((ch.lr t k).valid = 1#1 ∧ (ch.lr t k).hop = 0#2) := by
          intro c; rw [if_pos c] at ev; exact absurd ev (by simp)
        rw [if_neg c]; simp [ReadChainP.arrN, ha]
      | some a =>
        rw [ha] at ev
        have c : (ch.lr t k).valid = 1#1 ∧ (ch.lr t k).hop = 0#2 := by
          by_cases c : (ch.lr t k).valid = 1#1 ∧ (ch.lr t k).hop = 0#2
          · exact c
          · rw [if_neg c] at ev; exact absurd ev (by simp)
        rw [if_pos c]; simp [ReadChainP.arrN, ha]
    have hq' : ch.q (t + 1) k =
        ch.rest t k ++ ((ch.cell t k).fifoX ++ (if ch.req t k = 1#1 then [(ch.addr t k).toNat] else [])) := by
      rw [ch.qS, pop, List.append_assoc]
    have hlen : ((ch.cell t k).fifoX ++ (if ch.req t k = 1#1 then [(ch.addr t k).toNat] else [])).length ≤ 2 := by
      have := ch.c1 (t + 1) k hk
      rw [hq', List.length_append] at this; omega
    obtain ⟨e, hn'⟩ := cell_stepB (ch.sf t k = true) (ch.cell t k) (ch.req t k) (ch.addr t k) hn hlen
    rw [Bool.decide_eq_true] at e hn'
    have e' : (ch.cell t k).fifoX ++ (if ch.req t k = 1#1 then [(ch.addr t k).toNat] else []) =
        ((ch.snd t k).map BitVec.toNat).toList ++
          (cellNextB (ch.sf t k) (ch.cell t k) (ch.req t k) (ch.addr t k)).fifoX := e
    have hc : ch.cell (t + 1) k = cellNextB (ch.sf t k) (ch.cell t k) (ch.req t k) (ch.addr t k) := ch.cellS t k
    rw [hc]
    refine ⟨?_, hn'⟩
    rw [hq', e', ch.infl_next, List.append_assoc]

/-- A response to the core answers the tile's oldest outstanding read, with that word of its memory. -/
theorem ReadChainP.safe (ch : ReadChainP) (k : Nat) (hk : k < 4) (t : Nat)
    (hv : (ch.lr t k).valid = 1#1 ∧ (ch.lr t k).hop = 0#2) :
    ∃ a rest, ch.q t k = a :: rest ∧ (ch.lr t k).pay = ch.mem k a := by
  have ev := ch.rd_event t k hk
  unfold tileEv at ev; rw [if_pos hv] at ev
  cases ha : ch.arr t k with
  | none => rw [ha] at ev; exact absurd ev (by simp)
  | some a =>
    rw [ha] at ev
    refine ⟨a.toNat, ch.rest t k ++ (ch.cell t k).fifoX, ?_, by simpa using ev⟩
    rw [(ch.inv k hk t).1, ch.infl_head]; simp [ReadChainP.arrN, ha]

theorem ReadChainP.arr_valid (ch : ReadChainP) (k : Nat) (hk : k < 4) (u : Nat) (a : BitVec 4)
    (ha : ch.arr u k = some a) : (ch.lr u k).valid = 1#1 ∧ (ch.lr u k).hop = 0#2 := by
  have ev := ch.rd_event u k hk
  rw [ha] at ev; unfold tileEv at ev
  by_cases c : (ch.lr u k).valid = 1#1 ∧ (ch.lr u k).hop = 0#2
  · exact c
  · rw [if_neg c] at ev; exact absurd ev (by simp)



/-! ## Stop and wait: the sends of a tile are `2k + 2` cycles apart -/

theorem ReadChainP.mine_arr (ch : ReadChainP) (k : Nat) (hk : k < 4) (u : Nat)
    (hv : (ch.lr u k).valid = 1#1 ∧ (ch.lr u k).hop = 0#2) :
    2 * k + 2 ≤ u ∧ ch.snd (u - (2 * k + 2)) k ≠ none := by
  have ev := ch.rd_event u k hk
  unfold tileEv at ev; rw [if_pos hv] at ev
  unfold ReadChainP.arr at ev
  by_cases h : 2 * k + 2 ≤ u
  · rw [if_pos h] at ev
    refine ⟨h, fun hn => ?_⟩
    rw [hn] at ev; exact absurd ev (by simp)
  · rw [if_neg h] at ev; exact absurd ev (by simp)

theorem ReadChainP.snd_mine (ch : ReadChainP) (k : Nat) (hk : k < 4) (s : Nat) (h : ch.snd s k ≠ none) :
    (ch.lr (s + (2 * k + 2)) k).valid = 1#1 ∧ (ch.lr (s + (2 * k + 2)) k).hop = 0#2 := by
  cases hs : ch.snd s k with
  | none => exact absurd hs h
  | some a =>
    exact ch.arr_valid k hk _ a (by rw [ReadChainP.arr, if_pos (by omega), Nat.add_sub_cancel]; exact hs)

theorem ReadChainP.sent_busy (ch : ReadChainP) (k s : Nat) (h : ch.snd s k ≠ none) : ch.busy (s + 1) k = 1#1 := by
  obtain ⟨a, b⟩ := (ch.snd_iff s k).mp h
  rw [ch.busyS]; exact busyNext_sent _ _ _ _ _ _ a b

theorem ReadChainP.busy_keep (ch : ReadChainP) (k t : Nat) (hb : ch.busy t k = 1#1)
    (hm : ¬ ((ch.lr t k).valid = 1#1 ∧ (ch.lr t k).hop = 0#2)) : ch.busy (t + 1) k = 1#1 := by
  rw [ch.busyS]; exact busyNext_keep _ _ _ _ _ _ hb hm

theorem ReadChainP.busy_nosend (ch : ReadChainP) (k t : Nat) (hb : ch.busy t k = 1#1)
    (hm : ¬ ((ch.lr t k).valid = 1#1 ∧ (ch.lr t k).hop = 0#2)) : ch.snd t k = none := by
  apply Classical.byContradiction
  intro h
  rcases sfB_ok _ _ _ _ ((ch.snd_iff t k).mp h).1 with hz | hmine
  · rw [hb] at hz; exact absurd hz (by decide)
  · exact hm hmine

theorem ReadChainP.srun (ch : ReadChainP) (k : Nat) (hk : k < 4) : ∀ s, ch.snd s k ≠ none → ∀ d, d ≤ 2 * k + 1 →
    ch.busy (s + 1 + d) k = 1#1 ∧ (d ≤ 2 * k → ch.snd (s + 1 + d) k = none) := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s IH =>
    intro hs
    have nomine : ∀ d, d ≤ 2 * k →
        ¬ ((ch.lr (s + 1 + d) k).valid = 1#1 ∧ (ch.lr (s + 1 + d) k).hop = 0#2) := by
      intro d hd hm
      obtain ⟨hle, hsnd⟩ := ch.mine_arr k hk _ hm
      have hlt : s + 1 + d - (2 * k + 2) < s := by omega
      have := (IH _ hlt hsnd (2 * k - d) (by omega)).2 (by omega)
      have e : s + 1 + d - (2 * k + 2) + 1 + (2 * k - d) = s := by omega
      rw [e] at this
      exact hs this
    have hb : ∀ d, d ≤ 2 * k + 1 → ch.busy (s + 1 + d) k = 1#1 := by
      intro d
      induction d with
      | zero => intro _; exact ch.sent_busy k s hs
      | succ d ih => intro hd; exact ch.busy_keep k (s + 1 + d) (ih (by omega)) (nomine d (by omega))
    intro d hd
    exact ⟨hb d hd, fun hd2 => ch.busy_nosend k _ (hb d hd) (nomine d hd2)⟩

theorem ReadChainP.gap (ch : ReadChainP) (k : Nat) (hk : k < 4) (s1 s2 : Nat) (h1 : ch.snd s1 k ≠ none)
    (h2 : ch.snd s2 k ≠ none) (hlt : s1 < s2) : s1 + (2 * k + 2) ≤ s2 := by
  by_cases h : s1 + (2 * k + 2) ≤ s2
  · exact h
  · have := (ch.srun k hk s1 h1 (s2 - s1 - 1) (by omega)).2 (by omega)
    have e : s1 + 1 + (s2 - s1 - 1) = s2 := by omega
    rw [e] at this; exact absurd this h2

theorem ReadChainP.busy_src (ch : ReadChainP) (k : Nat) (hk : k < 4) :
    ∀ t, ch.busy t k = 1#1 → ∃ s, s < t ∧ t ≤ s + (2 * k + 2) ∧ ch.snd s k ≠ none := by
  intro t
  induction t with
  | zero => intro h; rw [ch.busy0] at h; exact absurd h (by decide)
  | succ t ih =>
    intro h
    by_cases hs : ch.snd t k = none
    · have h' := h
      rw [ch.busyS] at h'
      rcases busyNext_src _ _ _ _ _ _ h' with ⟨a, b⟩ | ⟨a, b⟩
      · exact absurd hs ((ch.snd_iff t k).mpr ⟨a, b⟩)
      · obtain ⟨s, h1, h2, h3⟩ := ih a
        refine ⟨s, by omega, ?_, h3⟩
        have hne : t ≠ s + (2 * k + 2) := by
          intro e
          have hm := ch.snd_mine k hk s h3
          rw [← e] at hm
          exact b hm
        omega
    · exact ⟨t, by omega, by omega, hs⟩

theorem ReadChainP.infl_busy (ch : ReadChainP) (k : Nat) (hk : k < 4) (t : Nat) (hi : ch.infl t k ≠ []) :
    ch.busy t k = 1#1 := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hi
  obtain ⟨u, hu, hau⟩ := List.mem_filterMap.mp ha
  have hr := List.mem_range'_1.mp hu
  cases hb : ch.arr u k with
  | none => simp [ReadChainP.arrN, hb] at hau
  | some b =>
    unfold ReadChainP.arr at hb
    by_cases h : 2 * k + 2 ≤ u
    · rw [if_pos h] at hb
      have hsn : ch.snd (u - (2 * k + 2)) k ≠ none := by rw [hb]; simp
      have := (ch.srun k hk (u - (2 * k + 2)) hsn (t - (u - (2 * k + 2)) - 1) (by omega)).1
      have e : u - (2 * k + 2) + 1 + (t - (u - (2 * k + 2)) - 1) = t := by omega
      rw [e] at this; exact this
    · rw [if_neg h] at hb; exact absurd hb (by simp)

/-! ## The link from behind is free soon -/

theorem ReadChainP.src (ch : ReadChainP) (u j : Nat) (hj : j ≤ 4) (hv : (ch.lq u j).valid = 1#1) :
    ∃ h, j + h < 4 ∧ h + 1 ≤ u ∧ ch.snd (u - 1 - h) (j + h) ≠ none := by
  have hb : ∃ t0, u = t0 + 1 + (ch.lq u j).hop.toNat ∧ j + (ch.lq u j).hop.toNat < 4 ∧
      ch.snd t0 (j + (ch.lq u j).hop.toNat) = some (ch.lq u j).pay := ch.toP.back u j hj hv
  obtain ⟨t0, e, lt, s⟩ := hb
  refine ⟨(ch.lq u j).hop.toNat, lt, by omega, ?_⟩
  have e2 : u - 1 - (ch.lq u j).hop.toNat = t0 := by omega
  rw [e2, s]; simp

theorem ReadChainP.pair_ne (ch : ReadChainP) (j u1 u2 h1 h2 : Nat) (hu : u1 < u2) (hd : u2 < u1 + 4) (hj : 1 ≤ j)
    (hj1 : j + h1 < 4) (a1 : h1 + 1 ≤ u1) (a2 : h2 + 1 ≤ u2)
    (s1 : ch.snd (u1 - 1 - h1) (j + h1) ≠ none) (s2 : ch.snd (u2 - 1 - h2) (j + h2) ≠ none) : h1 ≠ h2 := by
  intro e; subst e
  have := ch.gap (j + h1) hj1 _ _ s1 s2 (by omega)
  omega

theorem ReadChainP.free_soon (ch : ReadChainP) (k : Nat) (hk : k < 4) (t : Nat) :
    ∃ i, i ≤ 3 - k ∧ (ch.lq (t + i) (k + 1)).valid = 0#1 := by
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk4 with rfl | rfl | rfl | rfl
  · rcases bv1_cases (ch.lq (t + 0) 1).valid with h0 | h0
    · exact ⟨0, by omega, h0⟩
    rcases bv1_cases (ch.lq (t + 1) 1).valid with h1 | h1
    · exact ⟨1, by omega, h1⟩
    rcases bv1_cases (ch.lq (t + 2) 1).valid with h2 | h2
    · exact ⟨2, by omega, h2⟩
    rcases bv1_cases (ch.lq (t + 3) 1).valid with h3 | h3
    · exact ⟨3, by omega, h3⟩
    exfalso
    obtain ⟨a0, b0, c0, d0⟩ := ch.src (t + 0) 1 (by omega) h0
    obtain ⟨a1, b1, c1, d1⟩ := ch.src (t + 1) 1 (by omega) h1
    obtain ⟨a2, b2, c2, d2⟩ := ch.src (t + 2) 1 (by omega) h2
    obtain ⟨a3, b3, c3, d3⟩ := ch.src (t + 3) 1 (by omega) h3
    have n01 := ch.pair_ne 1 (t + 0) (t + 1) a0 a1 (by omega) (by omega) (by omega) b0 c0 c1 d0 d1
    have n02 := ch.pair_ne 1 (t + 0) (t + 2) a0 a2 (by omega) (by omega) (by omega) b0 c0 c2 d0 d2
    have n03 := ch.pair_ne 1 (t + 0) (t + 3) a0 a3 (by omega) (by omega) (by omega) b0 c0 c3 d0 d3
    have n12 := ch.pair_ne 1 (t + 1) (t + 2) a1 a2 (by omega) (by omega) (by omega) b1 c1 c2 d1 d2
    have n13 := ch.pair_ne 1 (t + 1) (t + 3) a1 a3 (by omega) (by omega) (by omega) b1 c1 c3 d1 d3
    have n23 := ch.pair_ne 1 (t + 2) (t + 3) a2 a3 (by omega) (by omega) (by omega) b2 c2 c3 d2 d3
    omega
  · rcases bv1_cases (ch.lq (t + 0) 2).valid with h0 | h0
    · exact ⟨0, by omega, h0⟩
    rcases bv1_cases (ch.lq (t + 1) 2).valid with h1 | h1
    · exact ⟨1, by omega, h1⟩
    rcases bv1_cases (ch.lq (t + 2) 2).valid with h2 | h2
    · exact ⟨2, by omega, h2⟩
    exfalso
    obtain ⟨a0, b0, c0, d0⟩ := ch.src (t + 0) 2 (by omega) h0
    obtain ⟨a1, b1, c1, d1⟩ := ch.src (t + 1) 2 (by omega) h1
    obtain ⟨a2, b2, c2, d2⟩ := ch.src (t + 2) 2 (by omega) h2
    have n01 := ch.pair_ne 2 (t + 0) (t + 1) a0 a1 (by omega) (by omega) (by omega) b0 c0 c1 d0 d1
    have n02 := ch.pair_ne 2 (t + 0) (t + 2) a0 a2 (by omega) (by omega) (by omega) b0 c0 c2 d0 d2
    have n12 := ch.pair_ne 2 (t + 1) (t + 2) a1 a2 (by omega) (by omega) (by omega) b1 c1 c2 d1 d2
    omega
  · rcases bv1_cases (ch.lq (t + 0) 3).valid with h0 | h0
    · exact ⟨0, by omega, h0⟩
    rcases bv1_cases (ch.lq (t + 1) 3).valid with h1 | h1
    · exact ⟨1, by omega, h1⟩
    exfalso
    obtain ⟨a0, b0, c0, d0⟩ := ch.src (t + 0) 3 (by omega) h0
    obtain ⟨a1, b1, c1, d1⟩ := ch.src (t + 1) 3 (by omega) h1
    have n01 := ch.pair_ne 3 (t + 0) (t + 1) a0 a1 (by omega) (by omega) (by omega) b0 c0 c1 d0 d1
    omega
  · exact ⟨0, by omega, ch.lqE (t + 0)⟩


/-! ## Liveness -/

theorem ReadChainP.hold (ch : ReadChainP) (k t : Nat) (hn : (ch.cell t k).n ≠ 0#2) (hb : ch.busy t k = 0#1) :
    ∀ m, (∀ j, j < m → (ch.lq (t + j) (k + 1)).valid = 1#1) →
      (ch.cell (t + m) k).n ≠ 0#2 ∧ ch.busy (t + m) k = 0#1 := by
  intro m
  induction m with
  | zero => intro _; exact ⟨hn, hb⟩
  | succ m ih =>
    intro hj
    obtain ⟨a, b⟩ := ih (fun j hjm => hj j (by omega))
    have hv := hj m (by omega)
    have hsf : sfB (ch.busy (t + m) k) (ch.lr (t + m) k).valid (ch.lr (t + m) k).hop
        (ch.lq (t + m) (k + 1)).valid = false := by
      rw [hv]; exact sfB_blocked _ _ _
    refine ⟨?_, ?_⟩
    · show (ch.cell (t + m + 1) k).n ≠ 0#2
      rw [ch.cellS, hsf]; exact cell_keepB _ _ _ a
    · show ch.busy (t + m + 1) k = 0#1
      rw [ch.busyS, hsf]; exact busyNext_blocked _ _ _ _ _ b

theorem ReadChainP.blocked (ch : ReadChainP) (k t : Nat) (hn : (ch.cell (t + 1) k).n ≠ 0#2)
    (hb : ch.busy (t + 1) k = 0#1) : (ch.lq t (k + 1)).valid = 1#1 := by
  rcases bv1_cases (ch.lq t (k + 1)).valid with h | h
  · exfalso
    rw [ch.cellS, h] at hn
    rw [ch.busyS, h] at hb
    have := cell_J _ _ _ _ _ _ hn
    rw [this] at hb; exact absurd hb (by decide)
  · exact h

/-- **Response window 8**: in every 8 consecutive cycles the tile gets a response or has no read outstanding. -/
theorem ReadChainP.live (ch : ReadChainP) (k : Nat) (hk : k < 4) (t : Nat) :
    ∃ u, t ≤ u ∧ u < t + 8 ∧ (ch.q u k = [] ∨ ((ch.lr u k).valid = 1#1 ∧ (ch.lr u k).hop = 0#2)) := by
  rcases bv1_cases (ch.busy t k) with hb | hb
  · have hi : ch.infl t k = [] := Classical.byContradiction (fun h => by
      have := ch.infl_busy k hk t h
      rw [hb] at this; exact absurd this (by decide))
    by_cases hf : (ch.cell t k).n = 0#2
    · refine ⟨t, Nat.le_refl t, by omega, Or.inl ?_⟩
      rw [(ch.inv k hk t).1, hi, (fifoX_nil _).mpr hf]; rfl
    · cases t with
      | zero => rw [ch.cell0] at hf; exact absurd rfl hf
      | succ t' =>
        have hblk := ch.blocked k t' hf hb
        obtain ⟨i, hi3, hfree', hmin⟩ :=
          first_free (fun i => (ch.lq (t' + i) (k + 1)).valid = 0#1) (3 - k) (ch.free_soon k hk t')
        have hfree : (ch.lq (t' + i) (k + 1)).valid = 0#1 := hfree'
        have hi0 : i ≠ 0 := by
          intro e; subst e
          have h0 : (ch.lq t' (k + 1)).valid = 0#1 := hfree
          rw [hblk] at h0; exact absurd h0 (by decide)
        obtain ⟨hn, hbz⟩ := ch.hold k (t' + 1) hf hb (i - 1) (fun j hj => by
          rcases bv1_cases (ch.lq (t' + 1 + j) (k + 1)).valid with h | h
          · have e2 : t' + (j + 1) = t' + 1 + j := by omega
            exact absurd (show (ch.lq (t' + (j + 1)) (k + 1)).valid = 0#1 by rw [e2]; exact h)
              (hmin (j + 1) (by omega))
          · exact h)
        have e : t' + 1 + (i - 1) = t' + i := by omega
        rw [e] at hn hbz
        have hsf : ch.sf (t' + i) k = true := by
          show sfB _ _ _ _ = true
          rw [hbz, hfree]; exact sfB_go _ _
        have hsnd : ch.snd (t' + i) k ≠ none := (ch.snd_iff (t' + i) k).mpr ⟨hsf, Or.inl hn⟩
        exact ⟨t' + i + (2 * k + 2), by omega, by omega, Or.inr (ch.snd_mine k hk _ hsnd)⟩
  · obtain ⟨s, h1, h2, h3⟩ := ch.busy_src k hk t hb
    exact ⟨s + (2 * k + 2), h2, by omega, Or.inr (ch.snd_mine k hk s h3)⟩


/-- A fact about the circuit's `next` or `out`: unfold the netlist and decide it by bit-blasting. -/
macro "circP" : tactic => `(tactic| (
  simp only [Dead0cb3e64_Circuit.out, Dead0cb3e64_Circuit.next, cmpEq_uu, sfB, busyNext, decN] at *
  try spire_unfold
  all_goals bv_decide))

def xcellP (s : State) : Cell := ⟨decN s.x_v, s.x_fo, s.x_fn⟩
def wcellP (s : State) : Cell := ⟨decN s.w_v, s.w_fo, s.w_fn⟩

theorem next_phP (s : State) (i : Inputs) : (next s i).ph = s.ph + 1#2 := by circP

theorem xcell_nextP (s : State) (i : Inputs) (hv : s.x_v ≠ 2#2) :
    xcellP (next s i) = cellNextB (sfB s.x_busy i.xr_i_valid i.xr_i_hop i.xq_i_valid) (xcellP s)
      i.c_rda_req i.c_rda_addr := by
  apply Cell.eq_of
  · show decN (next s i).x_v = _
    simp only [cellNextB, xcellP, sfB, decN]; circP
  · show (next s i).x_fo = _
    simp only [cellNextB, xcellP, sfB, decN]; circP
  · show (next s i).x_fn = _
    simp only [cellNextB, xcellP, sfB, decN]; circP

theorem xbusy_nextP (s : State) (i : Inputs) (hv : s.x_v ≠ 2#2) :
    (next s i).x_busy = busyNext (sfB s.x_busy i.xr_i_valid i.xr_i_hop i.xq_i_valid) (decN s.x_v) i.c_rda_req
      i.xr_i_valid i.xr_i_hop s.x_busy := by
  simp only [busyNext, sfB, decN]; circP

theorem xv_nextP (s : State) (i : Inputs) (hv : s.x_v ≠ 2#2) : (next s i).x_v ≠ 2#2 := by circP

theorem wcell_nextP (s : State) (i : Inputs) (hv : s.w_v ≠ 2#2) :
    wcellP (next s i) = cellNextB (sfB s.w_busy i.wr_i_valid i.wr_i_hop i.wq_i_valid) (wcellP s)
      i.c_rdw_req i.c_rdw_addr := by
  apply Cell.eq_of
  · show decN (next s i).w_v = _
    simp only [cellNextB, wcellP, sfB, decN]; circP
  · show (next s i).w_fo = _
    simp only [cellNextB, wcellP, sfB, decN]; circP
  · show (next s i).w_fn = _
    simp only [cellNextB, wcellP, sfB, decN]; circP

theorem wbusy_nextP (s : State) (i : Inputs) (hv : s.w_v ≠ 2#2) :
    (next s i).w_busy = busyNext (sfB s.w_busy i.wr_i_valid i.wr_i_hop i.wq_i_valid) (decN s.w_v) i.c_rdw_req
      i.wr_i_valid i.wr_i_hop s.w_busy := by
  simp only [busyNext, sfB, decN]; circP

theorem wv_nextP (s : State) (i : Inputs) (hv : s.w_v ≠ 2#2) : (next s i).w_v ≠ 2#2 := by circP



theorem out_xqP (s : State) (i : Inputs) (hz : i.xq_i_valid = 1#1 ∨ i.xq_i_addr = 0#4) (hv : s.x_v ≠ 2#2) :
    (⟨(out s i).xq_o_valid, (out s i).xq_o_hop, (out s i).xq_o_addr⟩ : Flit (BitVec 4)) =
      merge (sendB (sfB s.x_busy i.xr_i_valid i.xr_i_hop i.xq_i_valid = true) (xcellP s) i.c_rda_req i.c_rda_addr)
        ⟨i.xq_i_valid, i.xq_i_hop, i.xq_i_addr⟩ := by
  by_cases h : sfB s.x_busy i.xr_i_valid i.xr_i_hop i.xq_i_valid = true ∧ decN s.x_v ≠ 0#2
  · have h1 : (out s i).xq_o_valid = 1#1 := by circP
    have h2 : (out s i).xq_o_hop = 0#2 := by circP
    have h3 : (out s i).xq_o_addr = (if decN s.x_v = 1#2 then s.x_fn else s.x_fo) := by circP
    have e : sendB (sfB s.x_busy i.xr_i_valid i.xr_i_hop i.xq_i_valid = true) (xcellP s) i.c_rda_req i.c_rda_addr = some (if decN s.x_v = 1#2 then s.x_fn else s.x_fo) := by
      by_cases hd1 : decN s.x_v = 1#2 <;> simp [sendB, xcellP, h.1, h.2, hd1]
    rw [e, h1, h2, h3]; rfl
  · by_cases h' : sfB s.x_busy i.xr_i_valid i.xr_i_hop i.xq_i_valid = true ∧ i.c_rda_req = 1#1
    · have h1 : (out s i).xq_o_valid = 1#1 := by circP
      have h2 : (out s i).xq_o_hop = 0#2 := by circP
      have h3 : (out s i).xq_o_addr = i.c_rda_addr := by circP
      have hz' : decN s.x_v = 0#2 := Classical.byContradiction (fun z => h ⟨h'.1, z⟩)
      have e : sendB (sfB s.x_busy i.xr_i_valid i.xr_i_hop i.xq_i_valid = true) (xcellP s) i.c_rda_req i.c_rda_addr = some i.c_rda_addr := by
        simp [sendB, xcellP, h'.1, h'.2, hz']
      rw [e, h1, h2, h3]; rfl
    · have h1 : (out s i).xq_o_valid = i.xq_i_valid := by circP
      have h2 : (out s i).xq_o_hop = i.xq_i_hop + 1 := by circP
      have h3 : (out s i).xq_o_addr = i.xq_i_addr := by circP
      have e : sendB (sfB s.x_busy i.xr_i_valid i.xr_i_hop i.xq_i_valid = true) (xcellP s) i.c_rda_req i.c_rda_addr = none := by
        by_cases p : sfB s.x_busy i.xr_i_valid i.xr_i_hop i.xq_i_valid = true
        · have hz' : decN s.x_v = 0#2 := Classical.byContradiction (fun z => h ⟨p, z⟩)
          have hr : ¬ i.c_rda_req = 1#1 := fun r => h' ⟨p, r⟩
          simp [sendB, xcellP, p, hz', hr]
        · simp [sendB, p]
      rw [e, h1, h2, h3]; rfl

theorem out_xq_zeroP (s : State) (i : Inputs) (hz : i.xq_i_valid = 1#1 ∨ i.xq_i_addr = 0#4)
    (hv : (out s i).xq_o_valid = 0#1) : (out s i).xq_o_addr = 0#4 := by circP

theorem out_wqP (s : State) (i : Inputs) (hz : i.wq_i_valid = 1#1 ∨ i.wq_i_addr = 0#4) (hv : s.w_v ≠ 2#2) :
    (⟨(out s i).wq_o_valid, (out s i).wq_o_hop, (out s i).wq_o_addr⟩ : Flit (BitVec 4)) =
      merge (sendB (sfB s.w_busy i.wr_i_valid i.wr_i_hop i.wq_i_valid = true) (wcellP s) i.c_rdw_req i.c_rdw_addr)
        ⟨i.wq_i_valid, i.wq_i_hop, i.wq_i_addr⟩ := by
  by_cases h : sfB s.w_busy i.wr_i_valid i.wr_i_hop i.wq_i_valid = true ∧ decN s.w_v ≠ 0#2
  · have h1 : (out s i).wq_o_valid = 1#1 := by circP
    have h2 : (out s i).wq_o_hop = 0#2 := by circP
    have h3 : (out s i).wq_o_addr = (if decN s.w_v = 1#2 then s.w_fn else s.w_fo) := by circP
    have e : sendB (sfB s.w_busy i.wr_i_valid i.wr_i_hop i.wq_i_valid = true) (wcellP s) i.c_rdw_req i.c_rdw_addr = some (if decN s.w_v = 1#2 then s.w_fn else s.w_fo) := by
      by_cases hd1 : decN s.w_v = 1#2 <;> simp [sendB, wcellP, h.1, h.2, hd1]
    rw [e, h1, h2, h3]; rfl
  · by_cases h' : sfB s.w_busy i.wr_i_valid i.wr_i_hop i.wq_i_valid = true ∧ i.c_rdw_req = 1#1
    · have h1 : (out s i).wq_o_valid = 1#1 := by circP
      have h2 : (out s i).wq_o_hop = 0#2 := by circP
      have h3 : (out s i).wq_o_addr = i.c_rdw_addr := by circP
      have hz' : decN s.w_v = 0#2 := Classical.byContradiction (fun z => h ⟨h'.1, z⟩)
      have e : sendB (sfB s.w_busy i.wr_i_valid i.wr_i_hop i.wq_i_valid = true) (wcellP s) i.c_rdw_req i.c_rdw_addr = some i.c_rdw_addr := by
        simp [sendB, wcellP, h'.1, h'.2, hz']
      rw [e, h1, h2, h3]; rfl
    · have h1 : (out s i).wq_o_valid = i.wq_i_valid := by circP
      have h2 : (out s i).wq_o_hop = i.wq_i_hop + 1 := by circP
      have h3 : (out s i).wq_o_addr = i.wq_i_addr := by circP
      have e : sendB (sfB s.w_busy i.wr_i_valid i.wr_i_hop i.wq_i_valid = true) (wcellP s) i.c_rdw_req i.c_rdw_addr = none := by
        by_cases p : sfB s.w_busy i.wr_i_valid i.wr_i_hop i.wq_i_valid = true
        · have hz' : decN s.w_v = 0#2 := Classical.byContradiction (fun z => h ⟨p, z⟩)
          have hr : ¬ i.c_rdw_req = 1#1 := fun r => h' ⟨p, r⟩
          simp [sendB, wcellP, p, hz', hr]
        · simp [sendB, p]
      rw [e, h1, h2, h3]; rfl

theorem out_wq_zeroP (s : State) (i : Inputs) (hz : i.wq_i_valid = 1#1 ∨ i.wq_i_addr = 0#4)
    (hv : (out s i).wq_o_valid = 0#1) : (out s i).wq_o_addr = 0#4 := by circP

theorem out_xrP (s : State) (i : Inputs) :
    (⟨(out s i).xr_o_valid, (out s i).xr_o_hop, (out s i).xr_o_data⟩ : Flit (BitVec 16)) =
      fwd ⟨i.xr_i_valid, i.xr_i_hop, i.xr_i_data⟩ := by
  have h1 : (out s i).xr_o_valid = if i.xr_i_valid = 1#1 ∧ i.xr_i_hop ≠ 0#2 then 1#1 else 0#1 := by circP
  have h2 : (out s i).xr_o_hop = i.xr_i_hop - 1 := by circP
  have h3 : (out s i).xr_o_data = i.xr_i_data := rfl
  rw [h1, h2, h3]; rfl

theorem out_wrP (s : State) (i : Inputs) :
    (⟨(out s i).wr_o_valid, (out s i).wr_o_hop, (out s i).wr_o_data⟩ : Flit (BitVec 16)) =
      fwd ⟨i.wr_i_valid, i.wr_i_hop, i.wr_i_data⟩ := by
  have h1 : (out s i).wr_o_valid = if i.wr_i_valid = 1#1 ∧ i.wr_i_hop ≠ 0#2 then 1#1 else 0#1 := by circP
  have h2 : (out s i).wr_o_hop = i.wr_i_hop - 1 := by circP
  have h3 : (out s i).wr_o_data = i.wr_i_data := rfl
  rw [h1, h2, h3]; rfl


theorem out_ywP (s : State) (i : Inputs) :
    (⟨(out s i).yw_o_valid, (out s i).yw_o_hop, ((out s i).yw_o_addr, (out s i).yw_o_data)⟩ :
        Flit (BitVec 4 × BitVec 44)) =
      merge (takeOf (s.ph = 0#2) i.c_wr_valid (i.c_wr_addr ||| i.yw_i_addr) (i.c_wr_data ||| i.yw_i_data))
        ⟨i.yw_i_valid, i.yw_i_hop, (i.yw_i_addr, i.yw_i_data)⟩ := by
  by_cases h : s.ph = 0#2 ∧ i.c_wr_valid = 1#1
  · have h1 : (out s i).yw_o_valid = 1#1 := by circP
    have h2 : (out s i).yw_o_hop = 0#2 := by circP
    have h3 : (out s i).yw_o_addr = i.c_wr_addr ||| i.yw_i_addr := by circP
    have h4 : (out s i).yw_o_data = i.c_wr_data ||| i.yw_i_data := by circP
    have e : takeOf (s.ph = 0#2) i.c_wr_valid (i.c_wr_addr ||| i.yw_i_addr) (i.c_wr_data ||| i.yw_i_data) =
        some (i.c_wr_addr ||| i.yw_i_addr, i.c_wr_data ||| i.yw_i_data) := if_pos h
    rw [e, h1, h2, h3, h4]; rfl
  · have h1 : (out s i).yw_o_valid = i.yw_i_valid := by circP
    have h2 : (out s i).yw_o_hop = i.yw_i_hop + 1 := by circP
    have h3 : (out s i).yw_o_addr = i.yw_i_addr := by circP
    have h4 : (out s i).yw_o_data = i.yw_i_data := by circP
    have e : takeOf (s.ph = 0#2) i.c_wr_valid (i.c_wr_addr ||| i.yw_i_addr) (i.c_wr_data ||| i.yw_i_data) = none :=
      if_neg h
    rw [e, h1, h2, h3, h4]; rfl

theorem out_yw_zeroP (s : State) (i : Inputs)
    (hz : i.yw_i_valid = 1#1 ∨ (i.yw_i_addr = 0#4 ∧ i.yw_i_data = 0#44))
    (hv : (out s i).yw_o_valid = 0#1) : (out s i).yw_o_addr = 0#4 ∧ (out s i).yw_o_data = 0#44 := by
  constructor <;> circP

theorem out_rda_validP (s : State) (i : Inputs) :
    (out s i).c_rda_valid = if i.xr_i_valid = 1#1 ∧ i.xr_i_hop = 0#2 then 1#1 else 0#1 := by circP
theorem out_rdw_validP (s : State) (i : Inputs) :
    (out s i).c_rdw_valid = if i.wr_i_valid = 1#1 ∧ i.wr_i_hop = 0#2 then 1#1 else 0#1 := by circP
theorem out_rda_dataP (s : State) (i : Inputs) : (out s i).c_rda_data = i.xr_i_data := rfl
theorem out_rdw_dataP (s : State) (i : Inputs) : (out s i).c_rdw_data = i.wr_i_data := rfl
theorem out_wr_readyP (s : State) (i : Inputs) : (out s i).c_wr_ready = if s.ph = 0#2 then 1#1 else 0#1 := by circP



section
variable (xmem wmem : Mem) (env : Nat → Nat → Nat → CoreOut)

/-- The grid of starting-point routers at cycle `t`, and what router `(r, c)` reads and drives in that cycle. -/
abbrev GP (t : Nat) : Grid State := run Dead0cb3e64_Circuit.machine xmem wmem env t
abbrev IP (t r c : Nat) : Inputs := routerIn (GP xmem wmem env t) (env t) r c
abbrev OP (t r c : Nat) : Outputs := out ((GP xmem wmem env t).s r c) (IP xmem wmem env t r c)

theorem s_succP (t r c : Nat) :
    (GP xmem wmem env (t + 1)).s r c = next ((GP xmem wmem env t).s r c) (IP xmem wmem env t r c) := rfl

/-- All routers count the same phase: the cycle number modulo 4. -/
theorem ph_eqP (r c : Nat) : ∀ t, ((GP xmem wmem env t).s r c).ph = BitVec.ofNat 2 t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [s_succP, next_phP, ih, BitVec.ofNat_add]

theorem slot_iffP (t r c : Nat) : ((GP xmem wmem env t).s r c).ph = 0#2 ↔ t % 4 = 0 := by
  rw [ph_eqP]; exact ph_zero t

theorem rin_xqP (t r c : Nat) :
    (⟨(IP xmem wmem env t r c).xq_i_valid, (IP xmem wmem env t r c).xq_i_hop, (IP xmem wmem env t r c).xq_i_addr⟩ :
        Flit (BitVec 4)) = pad ((GP xmem wmem env t).xq r) zq (c + 1) := rfl

theorem rin_wqP (t r c : Nat) :
    (⟨(IP xmem wmem env t r c).wq_i_valid, (IP xmem wmem env t r c).wq_i_hop, (IP xmem wmem env t r c).wq_i_addr⟩ :
        Flit (BitVec 4)) = pad (fun j => (GP xmem wmem env t).wq j c) zq (r + 1) := rfl

theorem rin_xrP (t r c : Nat) :
    (⟨(IP xmem wmem env t r c).xr_i_valid, (IP xmem wmem env t r c).xr_i_hop, (IP xmem wmem env t r c).xr_i_data⟩ :
        Flit (BitVec 16)) = (GP xmem wmem env t).xr r c := rfl

theorem rin_wrP (t r c : Nat) :
    (⟨(IP xmem wmem env t r c).wr_i_valid, (IP xmem wmem env t r c).wr_i_hop, (IP xmem wmem env t r c).wr_i_data⟩ :
        Flit (BitVec 16)) = (GP xmem wmem env t).wr r c := rfl

theorem rin_ywP (t r j : Nat) (hj : j < 4) :
    (⟨(IP xmem wmem env t r (3 - j)).yw_i_valid, (IP xmem wmem env t r (3 - j)).yw_i_hop,
        ((IP xmem wmem env t r (3 - j)).yw_i_addr, (IP xmem wmem env t r (3 - j)).yw_i_data)⟩ :
        Flit (BitVec 4 × BitVec 44)) = pad (fun j => (GP xmem wmem env t).yw r (3 - j)) zy (j + 1) := by
  have e : (⟨(IP xmem wmem env t r (3 - j)).yw_i_valid, (IP xmem wmem env t r (3 - j)).yw_i_hop,
      ((IP xmem wmem env t r (3 - j)).yw_i_addr, (IP xmem wmem env t r (3 - j)).yw_i_data)⟩ :
      Flit (BitVec 4 × BitVec 44)) = (if 0 < 3 - j then (GP xmem wmem env t).yw r (3 - j - 1) else zy) := rfl
  rw [e]
  by_cases h : j + 1 < 4
  · rw [pad_lt h, if_pos (by omega), show 3 - j - 1 = 3 - (j + 1) by omega]
  · rw [pad_ge h, if_neg (by omega)]

theorem rda_iffP (t r c : Nat) : (OP xmem wmem env t r c).c_rda_valid = 1#1 ↔
    ((GP xmem wmem env t).xr r c).valid = 1#1 ∧ ((GP xmem wmem env t).xr r c).hop = 0#2 := by
  rw [out_rda_validP]; exact ite_one _

theorem rdw_iffP (t r c : Nat) : (OP xmem wmem env t r c).c_rdw_valid = 1#1 ↔
    ((GP xmem wmem env t).wr r c).valid = 1#1 ∧ ((GP xmem wmem env t).wr r c).hop = 0#2 := by
  rw [out_rdw_validP]; exact ite_one _

theorem rdy_iffP (t r c : Nat) : (OP xmem wmem env t r c).c_wr_ready = 1#1 ↔ t % 4 = 0 := by
  rw [out_wr_readyP]; exact (ite_one _).trans (slot_iffP xmem wmem env t r c)

end

section
variable (xmem wmem : Mem) (env : Nat → Nat → Nat → CoreOut)

theorem zeroXP : ∀ t r c, ((GP xmem wmem env t).xq r c).valid = 0#1 → ((GP xmem wmem env t).xq r c).pay = 0#4 := by
  intro t
  induction t with
  | zero => intro r c _; rfl
  | succ t ih =>
    intro r c hv
    have hin : (pad ((GP xmem wmem env t).xq r) zq (c + 1)).valid = 1#1 ∨
        (pad ((GP xmem wmem env t).xq r) zq (c + 1)).pay = 0#4 := by
      by_cases h : c + 1 < 4
      · rw [pad_lt h]
        rcases bv1_cases ((GP xmem wmem env t).xq r (c + 1)).valid with z | z
        · exact Or.inr (ih _ _ z)
        · exact Or.inl z
      · rw [pad_ge h]; exact Or.inr rfl
    exact out_xq_zeroP ((GP xmem wmem env t).s r c) (IP xmem wmem env t r c) hin hv

theorem xq_inP (t r c : Nat) :
    (IP xmem wmem env t r c).xq_i_valid = 1#1 ∨ (IP xmem wmem env t r c).xq_i_addr = 0#4 := by
  have hin : (pad ((GP xmem wmem env t).xq r) zq (c + 1)).valid = 1#1 ∨
        (pad ((GP xmem wmem env t).xq r) zq (c + 1)).pay = 0#4 := by
      by_cases h : c + 1 < 4
      · rw [pad_lt h]
        rcases bv1_cases ((GP xmem wmem env t).xq r (c + 1)).valid with z | z
        · exact Or.inr (zeroXP xmem wmem env t _ _ z)
        · exact Or.inl z
      · rw [pad_ge h]; exact Or.inr rfl
  exact hin

theorem zeroWP : ∀ t r c, ((GP xmem wmem env t).wq r c).valid = 0#1 → ((GP xmem wmem env t).wq r c).pay = 0#4 := by
  intro t
  induction t with
  | zero => intro r c _; rfl
  | succ t ih =>
    intro r c hv
    have hin : (pad (fun j => (GP xmem wmem env t).wq j c) zq (r + 1)).valid = 1#1 ∨
        (pad (fun j => (GP xmem wmem env t).wq j c) zq (r + 1)).pay = 0#4 := by
      by_cases h : r + 1 < 4
      · rw [pad_lt h]
        rcases bv1_cases ((GP xmem wmem env t).wq (r + 1) c).valid with z | z
        · exact Or.inr (ih _ _ z)
        · exact Or.inl z
      · rw [pad_ge h]; exact Or.inr rfl
    exact out_wq_zeroP ((GP xmem wmem env t).s r c) (IP xmem wmem env t r c) hin hv

theorem wq_inP (t r c : Nat) :
    (IP xmem wmem env t r c).wq_i_valid = 1#1 ∨ (IP xmem wmem env t r c).wq_i_addr = 0#4 := by
  have hin : (pad (fun j => (GP xmem wmem env t).wq j c) zq (r + 1)).valid = 1#1 ∨
        (pad (fun j => (GP xmem wmem env t).wq j c) zq (r + 1)).pay = 0#4 := by
      by_cases h : r + 1 < 4
      · rw [pad_lt h]
        rcases bv1_cases ((GP xmem wmem env t).wq (r + 1) c).valid with z | z
        · exact Or.inr (zeroWP xmem wmem env t _ _ z)
        · exact Or.inl z
      · rw [pad_ge h]; exact Or.inr rfl
  exact hin

theorem zeroYP : ∀ t r c, ((GP xmem wmem env t).yw r c).valid = 0#1 →
    ((GP xmem wmem env t).yw r c).pay = (0#4, 0#44) := by
  intro t
  induction t with
  | zero => intro r c _; rfl
  | succ t ih =>
    intro r c hv
    have hin : (if 0 < c then (GP xmem wmem env t).yw r (c - 1) else zy).valid = 1#1 ∨
        (if 0 < c then (GP xmem wmem env t).yw r (c - 1) else zy).pay = (0#4, 0#44) := by
      by_cases h : 0 < c
      · rw [if_pos h]
        rcases bv1_cases ((GP xmem wmem env t).yw r (c - 1)).valid with z | z
        · exact Or.inr (ih _ _ z)
        · exact Or.inl z
      · rw [if_neg h]; exact Or.inr rfl
    have hin' : (IP xmem wmem env t r c).yw_i_valid = 1#1 ∨
        ((IP xmem wmem env t r c).yw_i_addr = 0#4 ∧ (IP xmem wmem env t r c).yw_i_data = 0#44) := by
      rcases hin with z | z
      · exact Or.inl z
      · exact Or.inr ⟨congrArg Prod.fst z, congrArg Prod.snd z⟩
    have hz := out_yw_zeroP ((GP xmem wmem env t).s r c) (IP xmem wmem env t r c) hin' hv
    show ((out ((GP xmem wmem env t).s r c) (IP xmem wmem env t r c)).yw_o_addr,
      (out ((GP xmem wmem env t).s r c) (IP xmem wmem env t r c)).yw_o_data) = (0#4, 0#44)
    rw [hz.1, hz.2]

theorem yw_inP (t r c : Nat) : (IP xmem wmem env t r c).yw_i_valid = 1#1 ∨
    ((IP xmem wmem env t r c).yw_i_addr = 0#4 ∧ (IP xmem wmem env t r c).yw_i_data = 0#44) := by
  have hin : (if 0 < c then (GP xmem wmem env t).yw r (c - 1) else zy).valid = 1#1 ∨
      (if 0 < c then (GP xmem wmem env t).yw r (c - 1) else zy).pay = (0#4, 0#44) := by
    by_cases h : 0 < c
    · rw [if_pos h]
      rcases bv1_cases ((GP xmem wmem env t).yw r (c - 1)).valid with z | z
      · exact Or.inr (zeroYP xmem wmem env t _ _ z)
      · exact Or.inl z
    · rw [if_neg h]; exact Or.inr rfl
  have hin' : (IP xmem wmem env t r c).yw_i_valid = 1#1 ∨
      ((IP xmem wmem env t r c).yw_i_addr = 0#4 ∧ (IP xmem wmem env t r c).yw_i_data = 0#44) := by
    rcases hin with z | z
    · exact Or.inl z
    · exact Or.inr ⟨congrArg Prod.fst z, congrArg Prod.snd z⟩
  exact hin'

end


section
variable (xmem wmem : Mem) (env : Nat → Nat → Nat → CoreOut)

theorem xv_okP : ∀ t r c, ((GP xmem wmem env t).s r c).x_v ≠ 2#2 := by
  intro t
  induction t with
  | zero => intro r c; exact (by decide : (0#2 : BitVec 2) ≠ 2#2)
  | succ t ih => intro r c; exact xv_nextP _ _ (ih r c)

theorem wv_okP : ∀ t r c, ((GP xmem wmem env t).s r c).w_v ≠ 2#2 := by
  intro t
  induction t with
  | zero => intro r c; exact (by decide : (0#2 : BitVec 2) ≠ 2#2)
  | succ t ih => intro r c; exact wv_nextP _ _ (ih r c)

end


section
variable (xmem wmem : Mem) (env : Nat → Nat → Nat → CoreOut)

/-- Row `r` toward the X port: the tile at distance `k` is the one in column `k`. -/
def xChainP (hc1 : KeepsC1 Dead0cb3e64_Circuit.machine xmem wmem env) (r : Nat) (hr : r < 4) : ReadChainP where
  mem := fun k a => xmem r k a
  cell := fun t k => xcellP ((GP xmem wmem env t).s r k)
  busy := fun t k => ((GP xmem wmem env t).s r k).x_busy
  req := fun t k => (env t r k).rda_req
  addr := fun t k => (env t r k).rda_addr
  lq := fun t j => pad ((GP xmem wmem env t).xq r) zq j
  lr := fun t j => (GP xmem wmem env t).xr r j
  q := fun t k => (GP xmem wmem env t).qa r k
  cell0 := fun _ => rfl
  busy0 := fun _ => rfl
  cellS := fun t k => xcell_nextP ((GP xmem wmem env t).s r k) (IP xmem wmem env t r k) (xv_okP xmem wmem env t r k)
  busyS := fun t k => xbusy_nextP ((GP xmem wmem env t).s r k) (IP xmem wmem env t r k) (xv_okP xmem wmem env t r k)
  lq0 := fun j => by
    show (pad ((GP xmem wmem env 0).xq r) zq j).valid = 0#1
    by_cases h : j < 4
    · rw [pad_lt h]; rfl
    · rw [pad_ge h]; rfl
  lqE := fun t => by
    show (pad ((GP xmem wmem env t).xq r) zq 4).valid = 0#1
    rw [pad_ge (by decide)]; rfl
  lqS := fun t j hj => by
    have h := out_xqP ((GP xmem wmem env t).s r j) (IP xmem wmem env t r j) (xq_inP xmem wmem env t r j) (xv_okP xmem wmem env t r j)
    show pad ((GP xmem wmem env (t + 1)).xq r) zq j = _
    rw [pad_lt hj]
    exact h
  lr0 := fun _ => rfl
  lrP := fun _ => rfl
  lrS := fun t j => by
    have h := out_xrP ((GP xmem wmem env t).s r j) (IP xmem wmem env t r j)
    rw [rin_xrP] at h
    exact h
  q0 := fun _ => rfl
  qS := fun t k => by
    show (if (OP xmem wmem env t r k).c_rda_valid = 1#1 then ((GP xmem wmem env t).qa r k).tail
      else (GP xmem wmem env t).qa r k) ++ _ = _
    rw [ite_iff (rda_iffP xmem wmem env t r k)]
  c1 := fun t k hk => (hc1 t r k hr hk).1

/-- Column `c` toward the W port: the tile at distance `k` is the one in row `k`. -/
def wChainP (hc1 : KeepsC1 Dead0cb3e64_Circuit.machine xmem wmem env) (c : Nat) (hc : c < 4) : ReadChainP where
  mem := fun k a => wmem k c a
  cell := fun t k => wcellP ((GP xmem wmem env t).s k c)
  busy := fun t k => ((GP xmem wmem env t).s k c).w_busy
  req := fun t k => (env t k c).rdw_req
  addr := fun t k => (env t k c).rdw_addr
  lq := fun t j => pad (fun j => (GP xmem wmem env t).wq j c) zq j
  lr := fun t j => (GP xmem wmem env t).wr j c
  q := fun t k => (GP xmem wmem env t).qw k c
  cell0 := fun _ => rfl
  busy0 := fun _ => rfl
  cellS := fun t k => wcell_nextP ((GP xmem wmem env t).s k c) (IP xmem wmem env t k c) (wv_okP xmem wmem env t k c)
  busyS := fun t k => wbusy_nextP ((GP xmem wmem env t).s k c) (IP xmem wmem env t k c) (wv_okP xmem wmem env t k c)
  lq0 := fun j => by
    show (pad (fun j => (GP xmem wmem env 0).wq j c) zq j).valid = 0#1
    by_cases h : j < 4
    · rw [pad_lt h]; rfl
    · rw [pad_ge h]; rfl
  lqE := fun t => by
    show (pad (fun j => (GP xmem wmem env t).wq j c) zq 4).valid = 0#1
    rw [pad_ge (by decide)]; rfl
  lqS := fun t j hj => by
    have h := out_wqP ((GP xmem wmem env t).s j c) (IP xmem wmem env t j c) (wq_inP xmem wmem env t j c) (wv_okP xmem wmem env t j c)
    show pad (fun j => (GP xmem wmem env (t + 1)).wq j c) zq j = _
    rw [pad_lt hj]
    exact h
  lr0 := fun _ => rfl
  lrP := fun _ => rfl
  lrS := fun t j => by
    have h := out_wrP ((GP xmem wmem env t).s j c) (IP xmem wmem env t j c)
    rw [rin_wrP] at h
    exact h
  q0 := fun _ => rfl
  qS := fun t k => by
    show (if (OP xmem wmem env t k c).c_rdw_valid = 1#1 then ((GP xmem wmem env t).qw k c).tail
      else (GP xmem wmem env t).qw k c) ++ _ = _
    rw [ite_iff (rdw_iffP xmem wmem env t k c)]
  c1 := fun t k hk => (hc1 t k c hk hc).2

/-- Row `r` toward the Y port, with the payload as the circuit computes it (the core's word OR the link's). -/
def yMP (r : Nat) : MergeChain (BitVec 4 × BitVec 44) where
  send := fun t j => takeOf (t % 4 = 0) (env t r (3 - j)).wr_valid
        ((env t r (3 - j)).wr_addr ||| (IP xmem wmem env t r (3 - j)).yw_i_addr)
        ((env t r (3 - j)).wr_data ||| (IP xmem wmem env t r (3 - j)).yw_i_data)
  link := fun t j => pad (fun j => (GP xmem wmem env t).yw r (3 - j)) zy j
  slot := fun _ _ h => if_neg (fun x => h x.1)
  init := fun j => by
    show (pad (fun j => (GP xmem wmem env 0).yw r (3 - j)) zy j).valid = 0#1
    by_cases h : j < 4
    · rw [pad_lt h]; rfl
    · rw [pad_ge h]; rfl
  last := fun t => by
    show (pad (fun j => (GP xmem wmem env t).yw r (3 - j)) zy 4).valid = 0#1
    rw [pad_ge (by decide)]; rfl
  next := fun t j hj => by
    have h := out_ywP ((GP xmem wmem env t).s r (3 - j)) (IP xmem wmem env t r (3 - j))
    rw [takeOf_congr (slot_iffP xmem wmem env t r (3 - j)), rin_ywP xmem wmem env t r j hj] at h
    show pad (fun j => (GP xmem wmem env (t + 1)).yw r (3 - j)) zy j = _
    rw [pad_lt hj]
    exact h


/-- Row `r` toward the Y port: the tile at distance `k` is the one in column `3 - k`. -/
def yChainP (r : Nat) : WriteChain where
  take := fun t k => takeOf (t % 4 = 0) (env t r (3 - k)).wr_valid (env t r (3 - k)).wr_addr (env t r (3 - k)).wr_data
  link := fun t j => pad (fun j => (GP xmem wmem env t).yw r (3 - j)) zy j
  acc := fun t k => (GP xmem wmem env t).acc r (3 - k)
  del := fun t k => (GP xmem wmem env t).del r (3 - k)
  slot := fun _ _ h => if_neg (fun x => h x.1)
  link0 := fun j => by
    show (pad (fun j => (GP xmem wmem env 0).yw r (3 - j)) zy j).valid = 0#1
    by_cases h : j < 4
    · rw [pad_lt h]; rfl
    · rw [pad_ge h]; rfl
  linkE := fun t => by
    show (pad (fun j => (GP xmem wmem env t).yw r (3 - j)) zy 4).valid = 0#1
    rw [pad_ge (by decide)]; rfl
  linkS := fun t j hj => by
    have h : pad (fun j => (GP xmem wmem env (t + 1)).yw r (3 - j)) zy j =
        merge (takeOf (t % 4 = 0) (env t r (3 - j)).wr_valid
        ((env t r (3 - j)).wr_addr ||| (IP xmem wmem env t r (3 - j)).yw_i_addr)
        ((env t r (3 - j)).wr_data ||| (IP xmem wmem env t r (3 - j)).yw_i_data))
          (pad (fun j => (GP xmem wmem env t).yw r (3 - j)) zy (j + 1)) := (yMP xmem wmem env r).next t j hj
    have e : takeOf (t % 4 = 0) (env t r (3 - j)).wr_valid
        ((env t r (3 - j)).wr_addr ||| (IP xmem wmem env t r (3 - j)).yw_i_addr)
        ((env t r (3 - j)).wr_data ||| (IP xmem wmem env t r (3 - j)).yw_i_data) =
        takeOf (t % 4 = 0) (env t r (3 - j)).wr_valid (env t r (3 - j)).wr_addr (env t r (3 - j)).wr_data := by
      by_cases ht : t % 4 = 0
      · have hq : (pad (fun j => (GP xmem wmem env t).yw r (3 - j)) zy (j + 1)).valid = 0#1 :=
          (yMP xmem wmem env r).quiet t j ht hj
        have hv : (IP xmem wmem env t r (3 - j)).yw_i_valid = 0#1 :=
          (congrArg Flit.valid (rin_ywP xmem wmem env t r j hj)).trans hq
        rcases yw_inP xmem wmem env t r (3 - j) with z | ⟨z1, z2⟩
        · rw [hv] at z; exact absurd z (by decide)
        · rw [z1, z2, BitVec.or_zero, BitVec.or_zero]
      · simp [takeOf, ht]
    rw [e] at h
    exact h
  acc0 := fun _ => rfl
  del0 := fun _ => rfl
  accS := fun t k => by
    show (GP xmem wmem env t).acc r (3 - k) ++ (if (env t r (3 - k)).wr_valid = 1#1 ∧
      (OP xmem wmem env t r (3 - k)).c_wr_ready = 1#1 then [((env t r (3 - k)).wr_addr.toNat, (env t r (3 - k)).wr_data)]
      else []) = _
    rw [logOf_takeOf]
    exact congrArg _ (ite_iff ((and_congr Iff.rfl (rdy_iffP xmem wmem env t r (3 - k))).trans And.comm) _ _)
  delS := fun t k hk => by
    show (GP xmem wmem env t).del r (3 - k) ++ (if ((GP xmem wmem env t).yw r 3).valid = 1#1 ∧
      ((GP xmem wmem env t).yw r 3).hop.toNat + (3 - k) = 3 then
      [(((GP xmem wmem env t).yw r 3).pay.1.toNat, ((GP xmem wmem env t).yw r 3).pay.2)] else []) = _
    have e0 : pad (fun j => (GP xmem wmem env t).yw r (3 - j)) zy 0 = (GP xmem wmem env t).yw r 3 := rfl
    rw [logOf_portEv, e0]
    exact congrArg _ (ite_iff (and_congr Iff.rfl ⟨fun h => by omega, fun h => by omega⟩) _ _)

end

theorem tile_okP (xmem wmem : Mem) (env : Nat → Nat → Nat → CoreOut)
    (hc1 : KeepsC1 Dead0cb3e64_Circuit.machine xmem wmem env) (r c : Nat) (hr : r < 4) (hc : c < 4) :
    TileOK 8 4 Dead0cb3e64_Circuit.machine xmem wmem env r c where
  rda_safe := fun t hv => (xChainP xmem wmem env hc1 r hr).safe c hc t ((rda_iffP xmem wmem env t r c).mp hv)
  rdw_safe := fun t hv => (wChainP xmem wmem env hc1 c hc).safe r hr t ((rdw_iffP xmem wmem env t r c).mp hv)
  rda_live := fun t => by
    obtain ⟨u, h1, h2, h3⟩ := (xChainP xmem wmem env hc1 r hr).live c hc t
    exact ⟨u, h1, h2, h3.imp id (rda_iffP xmem wmem env u r c).mpr⟩
  rdw_live := fun t => by
    obtain ⟨u, h1, h2, h3⟩ := (wChainP xmem wmem env hc1 c hc).live r hr t
    exact ⟨u, h1, h2, h3.imp id (rdw_iffP xmem wmem env u r c).mpr⟩
  wr_live := fun t =>
    ⟨4 * ((t + 3) / 4), by omega, by omega, (rdy_iffP xmem wmem env _ r c).mpr (Nat.mul_mod_right 4 _)⟩
  wr_safe := fun t => by
    have h : (GP xmem wmem env t).del r (3 - (3 - c)) <+: (GP xmem wmem env t).acc r (3 - (3 - c)) :=
      (yChainP xmem wmem env r).safe (3 - c) (by omega) t
    rw [show 3 - (3 - c) = c by omega] at h
    exact h
  wr_done := fun t => by
    have h : (GP xmem wmem env t).acc r (3 - (3 - c)) <+: (GP xmem wmem env (t + 4)).del r (3 - (3 - c)) :=
      (yChainP xmem wmem env r).done (3 - c) (by omega) t
    rw [show 3 - (3 - c) = c by omega] at h
    exact h

/-- **The starting-point router keeps the grid contractP**: every read is answered correctly and in order, a waiting
    read within 12 cycles, `wr_ready` comes within 12 cycles (in fact every 4th cycle), and every accepted write is
    stored in the Y memory within 4 cycles, for every traffic that keeps C1 and for all time. -/
theorem contractP : RouterGrid.Contract 8 4 Dead0cb3e64_Circuit.machine :=
  fun xmem wmem env hc1 r c hr hc => tile_okP xmem wmem env hc1 r c hr hc

/-- The starting point keeps the slot's statement with the window 14 (which is within the slot's cap): the window 12 at
    its own ports, and the 2 cycles of the register stage. -/
theorem golden_contract : Spec.Correct 10 Dead0cb3e64_Circuit.machine :=
  ⟨by decide, contractP.mono (by decide) (by decide)⟩

end PrioProof

namespace Dead0cb3e64_Proof
open SpireSemantics Interface

theorem implements : Spec.Correct 10 Dead0cb3e64_Circuit.machine :=
  PrioProof.golden_contract

end Dead0cb3e64_Proof
