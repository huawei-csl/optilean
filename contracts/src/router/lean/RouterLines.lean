-- The starting point's proof, first half: lines of routers with fixed slots and hop tags, without the circuit.
-- A read line answers every request in order within 12 cycles; a write line stores every accepted write within 4.
import Spec

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open SpireSemantics Interface

/-! ## Part A. Lines of routers with fixed slots and hop tags (independent of the circuit)

A line has four routers at distance 0..3 from its port. Every link has a register. -/
namespace RouterProof
open RouterGrid

theorem bv1_cases (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by revert v; decide
theorem hop_succ (h : BitVec 2) (hh : h.toNat < 3) : (h + 1).toNat = h.toNat + 1 := by revert h; decide
theorem hop_pred (h : BitVec 2) (hh : h ≠ 0) : (h - 1).toNat + 1 = h.toNat := by revert h; decide
theorem hop_zero (h : BitVec 2) : h = 0 ↔ h.toNat = 0 := by revert h; decide
theorem hop_ofNat (k : Nat) (hk : k < 4) : (BitVec.ofNat 2 k).toNat = k := by simp [BitVec.toNat_ofNat]; omega

/-- What a router puts on the link toward the port: its own flit with tag 0, else the flit from behind it with the
    tag raised by one. -/
def merge {α : Type} (own : Option α) (e : Flit α) : Flit α :=
  match own with
  | some p => ⟨1, 0, p⟩
  | none => ⟨e.valid, e.hop + 1, e.pay⟩

/-- A line toward a port. `send t k` is what the router at distance `k` sends of its own in cycle `t`; it sends
    only in the slot cycles (`t % 4 = 0`). `link t j` is the register behind router `j`; the port reads `link t 0`. -/
structure MergeChain (α : Type) where
  send : Nat → Nat → Option α
  link : Nat → Nat → Flit α
  slot : ∀ t k, t % 4 ≠ 0 → send t k = none
  init : ∀ j, (link 0 j).valid = 0#1
  last : ∀ t, (link t 4).valid = 0#1
  next : ∀ t j, j < 4 → link (t + 1) j = merge (send t j) (link t (j + 1))

variable {α β : Type}

/-- The flit a port sees for the tile at distance `k`. -/
def portEv (f : Flit α) (k : Nat) : Option α := if f.valid = 1#1 ∧ f.hop.toNat = k then some f.pay else none

/-- Every valid flit on a link was sent `hop + 1` cycles ago by the router `hop` places further out. -/
theorem MergeChain.back (ch : MergeChain α) : ∀ u j, j ≤ 4 → (ch.link u j).valid = 1#1 →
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

/-- In a slot cycle no flit arrives from behind (it would have tag 3 and no router is that far out). -/
theorem MergeChain.quiet (ch : MergeChain α) (t j : Nat) (ht : t % 4 = 0) (hj : j < 4) :
    (ch.link t (j + 1)).valid = 0#1 := by
  rcases bv1_cases (ch.link t (j + 1)).valid with h | h
  · exact h
  · obtain ⟨t0, e, lt, s⟩ := ch.back t (j + 1) (by omega) h
    have h0 : t0 % 4 = 0 := by
      by_cases h0 : t0 % 4 = 0
      · exact h0
      · rw [ch.slot t0 _ h0] at s; exact absurd s (by simp)
    omega

/-- A flit sent in a slot cycle moves one router per cycle and keeps count of the hops. -/
theorem MergeChain.fwd (ch : MergeChain α) (t0 k : Nat) (p : α) (hk : k < 4) (hs : ch.send t0 k = some p) :
    ∀ h, h ≤ k → ch.link (t0 + 1 + h) (k - h) = ⟨1, BitVec.ofNat 2 h, p⟩ := by
  have h0 : t0 % 4 = 0 := by
    by_cases h0 : t0 % 4 = 0
    · exact h0
    · rw [ch.slot t0 _ h0] at hs; exact absurd hs (by simp)
  intro h
  induction h with
  | zero => intro _; rw [Nat.add_zero, Nat.sub_zero, ch.next t0 k hk, hs]; rfl
  | succ h ih =>
    intro hh
    have e1 : t0 + 1 + (h + 1) = (t0 + 1 + h) + 1 := by omega
    have e2 : k - h = (k - (h + 1)) + 1 := by omega
    rw [e1, ch.next _ _ (by omega), ch.slot _ _ (by omega), ← e2, ih (by omega)]
    simp only [merge]
    have h3 : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases h3 with rfl | rfl | rfl <;> rfl

/-- **A line toward a port is a delay line**: the port sees in cycle `t + 1 + k` what the router at distance `k`
    sent in cycle `t`, with tag `k`. -/
theorem MergeChain.arrive (ch : MergeChain α) (t k : Nat) (hk : k < 4) :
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
theorem MergeChain.early (ch : MergeChain α) (u k : Nat) (hu : u ≤ k) : portEv (ch.link u 0) k = none := by
  unfold portEv
  split
  · next hv =>
    obtain ⟨t0, e, -, -⟩ := ch.back u 0 (by omega) hv.1
    omega
  · rfl

/-- What a router passes on away from the port: a response for a tile further out, with the tag lowered by one. -/
def fwd (f : Flit β) : Flit β := ⟨if f.valid = 1#1 ∧ f.hop ≠ 0#2 then 1#1 else 0#1, f.hop - 1, f.pay⟩

/-- A line away from a port. `resp t` is the port's answer in cycle `t`; `link t j` is the register in front of
    router `j` (`link t 0` is the port's read register). -/
structure SplitChain (β : Type) where
  resp : Nat → Flit β
  link : Nat → Nat → Flit β
  init : ∀ j, (link 0 j).valid = 0#1
  port : ∀ t, link (t + 1) 0 = resp t
  next : ∀ t j, link (t + 1) (j + 1) = fwd (link t j)

/-- The response a router hands to its own core. -/
def tileEv (f : Flit β) : Option β := if f.valid = 1#1 ∧ f.hop = 0#2 then some f.pay else none

theorem SplitChain.at (ch : SplitChain β) (t : Nat) : ∀ j,
    (ch.link (t + 1 + j) j).pay = (ch.resp t).pay ∧
    ((ch.link (t + 1 + j) j).valid = 1#1 ↔ (ch.resp t).valid = 1#1 ∧ j ≤ (ch.resp t).hop.toNat) ∧
    ((ch.link (t + 1 + j) j).valid = 1#1 → (ch.link (t + 1 + j) j).hop.toNat + j = (ch.resp t).hop.toNat) := by
  intro j
  induction j with
  | zero => rw [Nat.add_zero, ch.port]; simp
  | succ j ih =>
    obtain ⟨hp, hv, hh⟩ := ih
    have e : t + 1 + (j + 1) = (t + 1 + j) + 1 := by omega
    rw [e, ch.next]
    simp only [fwd]
    refine ⟨hp, ?_, ?_⟩
    · constructor
      · intro h
        have h' : (ch.link (t + 1 + j) j).valid = 1#1 ∧ (ch.link (t + 1 + j) j).hop ≠ 0#2 := by
          by_cases c : (ch.link (t + 1 + j) j).valid = 1#1 ∧ (ch.link (t + 1 + j) j).hop ≠ 0#2
          · exact c
          · rw [if_neg c] at h; exact absurd h (by decide)
        have := hh h'.1
        have := (not_congr (hop_zero (ch.link (t + 1 + j) j).hop)).mp h'.2
        exact ⟨(hv.mp h'.1).1, by omega⟩
      · intro ⟨a, b⟩
        have v := hv.mpr ⟨a, by omega⟩
        have := hh v
        have nz : (ch.link (t + 1 + j) j).hop ≠ 0#2 := (not_congr (hop_zero _)).mpr (by omega)
        rw [if_pos ⟨v, nz⟩]
    · intro h
      have h' : (ch.link (t + 1 + j) j).valid = 1#1 ∧ (ch.link (t + 1 + j) j).hop ≠ 0#2 := by
        by_cases c : (ch.link (t + 1 + j) j).valid = 1#1 ∧ (ch.link (t + 1 + j) j).hop ≠ 0#2
        · exact c
        · rw [if_neg c] at h; exact absurd h (by decide)
      have := hh h'.1
      have := hop_pred _ h'.2
      omega

/-- **A line away from a port is a delay line**: the router at distance `k` hands its core in cycle `t + 1 + k`
    the port's answer of cycle `t`, if that carries tag `k`. -/
theorem SplitChain.arrive (ch : SplitChain β) (t k : Nat) :
    tileEv (ch.link (t + 1 + k) k) = portEv (ch.resp t) k := by
  obtain ⟨hp, hv, hh⟩ := ch.at t k
  unfold tileEv portEv
  by_cases c : (ch.link (t + 1 + k) k).valid = 1#1 ∧ (ch.link (t + 1 + k) k).hop = 0#2
  · have := hh c.1
    have := (hop_zero _).mp c.2
    rw [if_pos c, if_pos ⟨(hv.mp c.1).1, by omega⟩, hp]
  · rw [if_neg c, if_neg]
    intro ⟨a, b⟩
    have v := hv.mpr ⟨a, by omega⟩
    have := hh v
    exact c ⟨v, (hop_zero _).mpr (by omega)⟩

/-- Before cycle `k + 1` the router at distance `k` hands its core nothing. -/
theorem SplitChain.early (ch : SplitChain β) : ∀ u k, u ≤ k → (ch.link u k).valid = 0#1 := by
  intro u
  induction u with
  | zero => intro k _; exact ch.init k
  | succ u ih =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [ch.next]; simp [fwd, ih k' (by omega)]

end RouterProof

/-! ## Part B. The read cell of the starting point: two waiting requests, the oldest sent in a slot cycle -/
namespace RouterProof
open RouterGrid

/-- The registers of one read channel: the number of waiting requests and their addresses, oldest in `f0`. -/
structure Cell where
  n : BitVec 2
  f0 : BitVec 4
  f1 : BitVec 4

/-- The waiting requests, oldest first. -/
def Cell.fifo (c : Cell) : List Nat :=
  if c.n = 0#2 then [] else if c.n = 1#2 then [c.f0.toNat] else [c.f0.toNat, c.f1.toNat]

/-- What the cell sends in this cycle: the oldest waiting request, in a slot cycle. -/
def sendOf (slot : Prop) [Decidable slot] (c : Cell) : Option (BitVec 4) := if slot ∧ c.n ≠ 0#2 then some c.f0 else none

/-- The register update of the read channel, as the circuit computes it. -/
def cellNext (slot : Bool) (c : Cell) (req : BitVec 1) (a : BitVec 4) : Cell :=
  let send := slot && c.n != 0#2
  let left1 := if send then c.n == 2#2 else c.n == 1#2
  let left0 := if send then c.n == 1#2 else c.n == 0#2
  { n := if left0 then (if req = 1#1 then 1#2 else 0#2) else if left1 then (if req = 1#1 then 2#2 else 1#2) else 2#2,
    f0 := if req = 1#1 ∧ left0 then a else if send then c.f1 else c.f0,
    f1 := if req = 1#1 ∧ left1 then a else c.f1 }

theorem n_cases (n : BitVec 2) (h : n ≠ 3#2) : n = 0#2 ∨ n = 1#2 ∨ n = 2#2 := by revert n; decide

/-- One cycle of the cell, as lists: the waiting requests and a new one are the sent one and the new waiting list.
    The premise is C1 (the sent request is still outstanding). -/
theorem cell_step (slot : Prop) [Decidable slot] (c : Cell) (req : BitVec 1) (a : BitVec 4) (hn : c.n ≠ 3#2)
    (hlen : (c.fifo ++ (if req = 1#1 then [a.toNat] else [])).length ≤ 2) :
    c.fifo ++ (if req = 1#1 then [a.toNat] else []) =
        ((sendOf slot c).map BitVec.toNat).toList ++ (cellNext (decide slot) c req a).fifo ∧
      (cellNext (decide slot) c req a).n ≠ 3#2 := by
  obtain ⟨n, f0, f1⟩ := c
  simp only at hn
  rcases n_cases n hn with rfl | rfl | rfl <;> rcases bv1_cases req with rfl | rfl <;> by_cases hs : slot <;>
    simp [Cell.fifo, cellNext, sendOf, hs] at hlen ⊢

/-- Outside a slot cycle a waiting request stays. -/
theorem cell_keep (c : Cell) (req : BitVec 1) (a : BitVec 4) (h : c.n ≠ 0#2) : (cellNext false c req a).n ≠ 0#2 := by
  obtain ⟨n, f0, f1⟩ := c
  simp only at h
  simp only [cellNext]
  rcases bv1_cases req with rfl | rfl <;> revert n <;> decide

theorem fifo_nil (c : Cell) : c.fifo = [] ↔ c.n = 0#2 := by
  unfold Cell.fifo; repeat' split
  all_goals simp_all

end RouterProof

/-! ## Part C. A read line: requests toward the port, responses back -/
namespace RouterProof
open RouterGrid

/-- One read line of the array over time (cycle, distance from the port): the cells, the core's requests, the
    request and response links, the memory behind the port, and the outstanding reads per tile; with the rules by
    which they evolve, and C1. A row is such a line for X, a column for W. -/
structure ReadChain where
  mem : Nat → Nat → BitVec 16
  cell : Nat → Nat → Cell
  req : Nat → Nat → BitVec 1
  addr : Nat → Nat → BitVec 4
  lq : Nat → Nat → Flit (BitVec 4)
  lr : Nat → Nat → Flit (BitVec 16)
  q : Nat → Nat → List Nat
  cell0 : ∀ k, cell 0 k = ⟨0, 0, 0⟩
  cellS : ∀ t k, cell (t + 1) k = cellNext (decide (t % 4 = 0)) (cell t k) (req t k) (addr t k)
  lq0 : ∀ j, (lq 0 j).valid = 0#1
  lqE : ∀ t, (lq t 4).valid = 0#1
  lqS : ∀ t j, j < 4 → lq (t + 1) j = merge (sendOf (t % 4 = 0) (cell t j)) (lq t (j + 1))
  lr0 : ∀ j, (lr 0 j).valid = 0#1
  lrP : ∀ t, lr (t + 1) 0 = ⟨(lq t 0).valid, (lq t 0).hop, mem (lq t 0).hop.toNat (lq t 0).pay.toNat⟩
  lrS : ∀ t j, lr (t + 1) (j + 1) = fwd (lr t j)
  q0 : ∀ k, q 0 k = []
  qS : ∀ t k, q (t + 1) k = (if (lr t k).valid = 1#1 ∧ (lr t k).hop = 0#2 then (q t k).tail else q t k) ++
    (if req t k = 1#1 then [(addr t k).toNat] else [])
  c1 : ∀ t k, k < 4 → (q t k).length ≤ 2

def ReadChain.toMerge (ch : ReadChain) : MergeChain (BitVec 4) :=
  { send := fun t k => sendOf (t % 4 = 0) (ch.cell t k), link := ch.lq,
    slot := fun t k h => by simp [sendOf, h], init := ch.lq0, last := ch.lqE, next := ch.lqS }

def ReadChain.toSplit (ch : ReadChain) : SplitChain (BitVec 16) :=
  { resp := fun t => ⟨(ch.lq t 0).valid, (ch.lq t 0).hop, ch.mem (ch.lq t 0).hop.toNat (ch.lq t 0).pay.toNat⟩,
    link := ch.lr, init := ch.lr0, port := ch.lrP, next := ch.lrS }

/-- A port that answers with the word of the tile named by the tag. -/
theorem portEv_map {α β : Type} (f : Flit α) (g : Nat → α → β) (k : Nat) :
    portEv (⟨f.valid, f.hop, g f.hop.toNat f.pay⟩ : Flit β) k = (portEv f k).map (g k) := by
  show (if f.valid = 1#1 ∧ f.hop.toNat = k then some (g f.hop.toNat f.pay) else none) =
    Option.map (g k) (if f.valid = 1#1 ∧ f.hop.toNat = k then some f.pay else none)
  by_cases c : f.valid = 1#1 ∧ f.hop.toNat = k
  · rw [if_pos c, if_pos c, c.2]; rfl
  · rw [if_neg c, if_neg c]; rfl

/-- The request whose response reaches the tile at distance `k` in cycle `u`: what it sent `2k + 2` cycles before. -/
def ReadChain.arr (ch : ReadChain) (u k : Nat) : Option (BitVec 4) :=
  if 2 * k + 2 ≤ u then sendOf ((u - (2 * k + 2)) % 4 = 0) (ch.cell (u - (2 * k + 2)) k) else none

/-- **The round trip is a delay line of `2k + 2` cycles**, and the response carries the word at the address sent. -/
theorem ReadChain.rd_event (ch : ReadChain) (u k : Nat) (hk : k < 4) :
    tileEv (ch.lr u k) = (ch.arr u k).map (fun a => ch.mem k a.toNat) := by
  by_cases h1 : u ≤ k
  · have hv : (ch.lr u k).valid = 0#1 := ch.toSplit.early u k h1
    have : ¬ (2 * k + 2 ≤ u) := by omega
    simp [tileEv, ReadChain.arr, hv, this]
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 + k := ⟨u - 1 - k, by omega⟩
    have e : tileEv (ch.lr (v + 1 + k) k) = portEv (ch.toSplit.resp v) k := ch.toSplit.arrive v k
    have e2 : portEv (ch.toSplit.resp v) k = (portEv (ch.lq v 0) k).map (fun a => ch.mem k a.toNat) :=
      portEv_map (ch.lq v 0) (fun h a => ch.mem h a.toNat) k
    rw [e, e2]
    by_cases h2 : v ≤ k
    · have : portEv (ch.lq v 0) k = none := ch.toMerge.early v k h2
      have h3 : ¬ (2 * k + 2 ≤ v + 1 + k) := by omega
      simp [this, ReadChain.arr, h3]
    · obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 + k := ⟨v - 1 - k, by omega⟩
      have : portEv (ch.lq (w + 1 + k) 0) k = sendOf (w % 4 = 0) (ch.cell w k) := ch.toMerge.arrive w k hk
      have h3 : w + 1 + k + 1 + k - (2 * k + 2) = w := by omega
      rw [this, ReadChain.arr, if_pos (by omega), h3]

def ReadChain.arrN (ch : ReadChain) (k u : Nat) : Option Nat := (ch.arr u k).map BitVec.toNat

/-- The requests of a tile that are on their way: the responses due in the next `2k + 2` cycles, in that order. -/
def ReadChain.infl (ch : ReadChain) (t k : Nat) : List Nat := (List.range' t (2 * k + 2)).filterMap (ch.arrN k)

def ReadChain.rest (ch : ReadChain) (t k : Nat) : List Nat := (List.range' (t + 1) (2 * k + 1)).filterMap (ch.arrN k)

theorem ReadChain.infl_head (ch : ReadChain) (t k : Nat) : ch.infl t k = (ch.arrN k t).toList ++ ch.rest t k := by
  unfold ReadChain.infl ReadChain.rest
  rw [show 2 * k + 2 = (2 * k + 1) + 1 from rfl, List.range'_succ, List.filterMap_cons]
  cases ch.arrN k t <;> simp

theorem ReadChain.infl_next (ch : ReadChain) (t k : Nat) :
    ch.infl (t + 1) k = ch.rest t k ++ ((sendOf (t % 4 = 0) (ch.cell t k)).map BitVec.toNat).toList := by
  unfold ReadChain.infl ReadChain.rest
  rw [show 2 * k + 2 = (2 * k + 1) + 1 from rfl, List.range'_concat, List.filterMap_append]
  congr 1
  have h1 : 2 * k + 2 ≤ t + 1 + 1 * (2 * k + 1) := by omega
  have h2 : t + 1 + 1 * (2 * k + 1) - (2 * k + 2) = t := by omega
  rw [List.filterMap_cons, List.filterMap_nil]
  simp only [ReadChain.arrN, ReadChain.arr]
  rw [if_pos h1, h2]
  cases sendOf (t % 4 = 0) (ch.cell t k) <;> rfl

/-- **Matching**: a tile's outstanding reads are its requests on the way, then its waiting requests. -/
theorem ReadChain.inv (ch : ReadChain) (k : Nat) (hk : k < 4) :
    ∀ t, ch.q t k = ch.infl t k ++ (ch.cell t k).fifo ∧ (ch.cell t k).n ≠ 3#2 := by
  intro t
  induction t with
  | zero =>
    rw [ch.q0, ch.cell0]
    refine ⟨?_, by decide⟩
    have : ch.infl 0 k = [] := by
      unfold ReadChain.infl
      rw [List.filterMap_eq_nil_iff]
      intro u hu
      have := List.mem_range'_1.mp hu
      have h3 : ¬ (2 * k + 2 ≤ u) := by omega
      simp [ReadChain.arrN, ReadChain.arr, h3]
    rw [this]; rfl
  | succ t ih =>
    obtain ⟨hq, hn⟩ := ih
    have ev := ch.rd_event t k hk
    have pop : (if (ch.lr t k).valid = 1#1 ∧ (ch.lr t k).hop = 0#2 then (ch.q t k).tail else ch.q t k) =
        ch.rest t k ++ (ch.cell t k).fifo := by
      rw [hq, ch.infl_head]
      unfold tileEv at ev
      cases ha : ch.arr t k with
      | none =>
        rw [ha] at ev
        have c : ¬ ((ch.lr t k).valid = 1#1 ∧ (ch.lr t k).hop = 0#2) := by
          intro c; rw [if_pos c] at ev; exact absurd ev (by simp)
        rw [if_neg c]; simp [ReadChain.arrN, ha]
      | some a =>
        rw [ha] at ev
        have c : (ch.lr t k).valid = 1#1 ∧ (ch.lr t k).hop = 0#2 := by
          by_cases c : (ch.lr t k).valid = 1#1 ∧ (ch.lr t k).hop = 0#2
          · exact c
          · rw [if_neg c] at ev; exact absurd ev (by simp)
        rw [if_pos c]; simp [ReadChain.arrN, ha]
    have hq' : ch.q (t + 1) k =
        ch.rest t k ++ ((ch.cell t k).fifo ++ (if ch.req t k = 1#1 then [(ch.addr t k).toNat] else [])) := by
      rw [ch.qS, pop, List.append_assoc]
    have hlen : ((ch.cell t k).fifo ++ (if ch.req t k = 1#1 then [(ch.addr t k).toNat] else [])).length ≤ 2 := by
      have := ch.c1 (t + 1) k hk
      rw [hq', List.length_append] at this; omega
    obtain ⟨e, hn'⟩ := cell_step (t % 4 = 0) (ch.cell t k) (ch.req t k) (ch.addr t k) hn hlen
    rw [ch.cellS]
    refine ⟨?_, hn'⟩
    rw [hq', e, ch.infl_next, List.append_assoc]

/-- A response to the core answers the tile's oldest outstanding read, with that word of its memory. -/
theorem ReadChain.safe (ch : ReadChain) (k : Nat) (hk : k < 4) (t : Nat)
    (hv : (ch.lr t k).valid = 1#1 ∧ (ch.lr t k).hop = 0#2) :
    ∃ a rest, ch.q t k = a :: rest ∧ (ch.lr t k).pay = ch.mem k a := by
  have ev := ch.rd_event t k hk
  unfold tileEv at ev; rw [if_pos hv] at ev
  cases ha : ch.arr t k with
  | none => rw [ha] at ev; exact absurd ev (by simp)
  | some a =>
    rw [ha] at ev
    refine ⟨a.toNat, ch.rest t k ++ (ch.cell t k).fifo, ?_, by simpa using ev⟩
    rw [(ch.inv k hk t).1, ch.infl_head]; simp [ReadChain.arrN, ha]

theorem ReadChain.arr_valid (ch : ReadChain) (k : Nat) (hk : k < 4) (u : Nat) (a : BitVec 4)
    (ha : ch.arr u k = some a) : (ch.lr u k).valid = 1#1 ∧ (ch.lr u k).hop = 0#2 := by
  have ev := ch.rd_event u k hk
  rw [ha] at ev; unfold tileEv at ev
  by_cases c : (ch.lr u k).valid = 1#1 ∧ (ch.lr u k).hop = 0#2
  · exact c
  · rw [if_neg c] at ev; exact absurd ev (by simp)

/-- A waiting request stays until the next slot cycle. -/
theorem ReadChain.hold (ch : ReadChain) (k t : Nat) (h : (ch.cell t k).n ≠ 0#2) :
    ∀ i, (∀ j, j < i → (t + j) % 4 ≠ 0) → (ch.cell (t + i) k).n ≠ 0#2 := by
  intro i
  induction i with
  | zero => intro _; exact h
  | succ i ih =>
    intro hj
    have hi := ih (fun j hji => hj j (by omega))
    have ns : decide ((t + i) % 4 = 0) = false := decide_eq_false (hj i (by omega))
    rw [show t + (i + 1) = (t + i) + 1 from rfl, ch.cellS, ns]
    exact cell_keep _ _ _ hi

/-- **Response window 12**: in every 12 consecutive cycles the tile gets a response or has no read outstanding.
    A waiting request is sent within 3 cycles and its response is back at most 8 cycles later. -/
theorem ReadChain.live (ch : ReadChain) (k : Nat) (hk : k < 4) (t : Nat) :
    ∃ u, t ≤ u ∧ u < t + 12 ∧ (ch.q u k = [] ∨ ((ch.lr u k).valid = 1#1 ∧ (ch.lr u k).hop = 0#2)) := by
  by_cases hi : ch.infl t k = []
  · by_cases hf : (ch.cell t k).n = 0#2
    · refine ⟨t, Nat.le_refl t, by omega, Or.inl ?_⟩
      rw [(ch.inv k hk t).1, hi, (fifo_nil _).mpr hf]; rfl
    · obtain ⟨i, hi4, hs, hns⟩ : ∃ i, i < 4 ∧ (t + i) % 4 = 0 ∧ ∀ j, j < i → (t + j) % 4 ≠ 0 :=
        ⟨(4 - t % 4) % 4, by omega, by omega, fun j hj => by omega⟩
      have hn := ch.hold k t hf i hns
      have ha : ch.arr (t + i + (2 * k + 2)) k = some (ch.cell (t + i) k).f0 := by
        rw [ReadChain.arr, if_pos (by omega), Nat.add_sub_cancel]; simp [sendOf, hs, hn]
      exact ⟨t + i + (2 * k + 2), by omega, by omega, Or.inr (ch.arr_valid k hk _ _ ha)⟩
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hi
    obtain ⟨u, hu, hau⟩ := List.mem_filterMap.mp ha
    have hr := List.mem_range'_1.mp hu
    cases hb : ch.arr u k with
    | none => simp [ReadChain.arrN, hb] at hau
    | some b => exact ⟨u, hr.1, by omega, Or.inr (ch.arr_valid k hk u b hb)⟩

end RouterProof

/-! ## Part D. A write line: writes toward the Y port -/
namespace RouterProof
open RouterGrid

/-- A write as the logs record it. -/
def logOf (o : Option (BitVec 4 × BitVec 44)) : List (Nat × BitVec 44) := (o.map fun p => (p.1.toNat, p.2)).toList

/-- One write line of the array over time (cycle, distance from the port): the write a router accepts from its core
    (`take`, only in slot cycles) and sends in the same cycle, the links, the log of accepted writes and the log of
    writes the port stored, per tile. -/
structure WriteChain where
  take : Nat → Nat → Option (BitVec 4 × BitVec 44)
  link : Nat → Nat → Flit (BitVec 4 × BitVec 44)
  acc : Nat → Nat → List (Nat × BitVec 44)
  del : Nat → Nat → List (Nat × BitVec 44)
  slot : ∀ t k, t % 4 ≠ 0 → take t k = none
  link0 : ∀ j, (link 0 j).valid = 0#1
  linkE : ∀ t, (link t 4).valid = 0#1
  linkS : ∀ t j, j < 4 → link (t + 1) j = merge (take t j) (link t (j + 1))
  acc0 : ∀ k, acc 0 k = []
  del0 : ∀ k, del 0 k = []
  accS : ∀ t k, acc (t + 1) k = acc t k ++ logOf (take t k)
  delS : ∀ t k, k < 4 → del (t + 1) k = del t k ++ logOf (portEv (link t 0) k)

def WriteChain.toMerge (ch : WriteChain) : MergeChain (BitVec 4 × BitVec 44) :=
  { send := ch.take, link := ch.link, slot := ch.slot, init := ch.link0, last := ch.linkE, next := ch.linkS }

theorem WriteChain.del_early (ch : WriteChain) (k : Nat) (hk : k < 4) : ∀ u, u ≤ k + 1 → ch.del u k = [] := by
  intro u
  induction u with
  | zero => intro _; exact ch.del0 k
  | succ u ih =>
    intro h
    have : portEv (ch.link u 0) k = none := ch.toMerge.early u k (by omega)
    rw [ch.delS u k hk, ih (by omega), this]; rfl

/-- **The write line is a delay line of `k + 1` cycles**: what the port has stored for a tile is what the router had
    accepted `k + 1` cycles before. -/
theorem WriteChain.delay (ch : WriteChain) (k : Nat) (hk : k < 4) : ∀ t, ch.del (t + (k + 1)) k = ch.acc t k := by
  intro t
  induction t with
  | zero => rw [Nat.zero_add, ch.del_early k hk (k + 1) (Nat.le_refl _), ch.acc0]
  | succ t ih =>
    have e : t + 1 + (k + 1) = (t + (k + 1)) + 1 := by omega
    have a : portEv (ch.link (t + (k + 1)) 0) k = ch.take t k := by
      rw [show t + (k + 1) = t + 1 + k by omega]; exact ch.toMerge.arrive t k hk
    rw [e, ch.delS _ k hk, ih, a, ch.accS]

theorem WriteChain.acc_mono (ch : WriteChain) (k t : Nat) : ∀ i, ch.acc t k <+: ch.acc (t + i) k := by
  intro i
  induction i with
  | zero => exact List.prefix_refl _
  | succ i ih =>
    rw [show t + (i + 1) = (t + i) + 1 from rfl, ch.accS]
    exact List.IsPrefix.trans ih (List.prefix_append _ _)

/-- The port stores only accepted writes, in order. -/
theorem WriteChain.safe (ch : WriteChain) (k : Nat) (hk : k < 4) (t : Nat) : ch.del t k <+: ch.acc t k := by
  by_cases h : t ≤ k + 1
  · rw [ch.del_early k hk t h]; exact List.nil_prefix
  · obtain ⟨v, rfl⟩ : ∃ v, t = v + (k + 1) := ⟨t - (k + 1), by omega⟩
    rw [ch.delay k hk v]; exact ch.acc_mono k v (k + 1)

/-- Every accepted write is stored within 4 cycles. -/
theorem WriteChain.done (ch : WriteChain) (k : Nat) (hk : k < 4) (t : Nat) : ch.acc t k <+: ch.del (t + 4) k := by
  have e : t + 4 = (t + (3 - k)) + (k + 1) := by omega
  rw [e, ch.delay k hk]; exact ch.acc_mono k t (3 - k)

end RouterProof
