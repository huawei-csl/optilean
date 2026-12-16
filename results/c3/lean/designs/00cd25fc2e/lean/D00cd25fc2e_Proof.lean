import Spec
import GoldenCircuitProof
import D00cd25fc2e_Circuit
import Std.Tactic.BVDecide

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open SpireSemantics Interface

namespace BypProof
open RouterGrid RouterProof D00cd25fc2e_Circuit

/-- What the cell sends: in a slot cycle the oldest waiting request, or else the core's request of this cycle. -/
def sendB (slot : Prop) [Decidable slot] (c : Cell) (req : BitVec 1) (a : BitVec 4) : Option (BitVec 4) :=
  if slot then (if c.n ≠ 0#2 then some c.f0 else if req = 1#1 then some a else none) else none

def cellNextB (slot : Bool) (c : Cell) (req : BitVec 1) (a : BitVec 4) : Cell :=
  let send := slot && c.n != 0#2
  let left1 := if send then c.n == 2#2 else c.n == 1#2
  let left0 := if send then c.n == 1#2 else c.n == 0#2
  { n := if left0 then (if req = 1#1 ∧ ¬ (slot = true ∧ c.n = 0#2) then 1#2 else 0#2)
          else if left1 then (if req = 1#1 then 2#2 else 1#2) else 2#2,
    f0 := if req = 1#1 ∧ left0 then a else if send then c.f1 else c.f0,
    f1 := if req = 1#1 ∧ left1 then a else c.f1 }

theorem cell_stepB (slot : Prop) [Decidable slot] (c : Cell) (req : BitVec 1) (a : BitVec 4) (hn : c.n ≠ 3#2)
    (hlen : (c.fifo ++ (if req = 1#1 then [a.toNat] else [])).length ≤ 2) :
    c.fifo ++ (if req = 1#1 then [a.toNat] else []) =
        ((sendB slot c req a).map BitVec.toNat).toList ++ (cellNextB (decide slot) c req a).fifo ∧
      (cellNextB (decide slot) c req a).n ≠ 3#2 := by
  obtain ⟨n, f0, f1⟩ := c
  simp only at hn
  rcases n_cases n hn with rfl | rfl | rfl <;> rcases bv1_cases req with rfl | rfl <;> by_cases hs : slot <;>
    simp [Cell.fifo, cellNextB, sendB, hs] at hlen ⊢

theorem cell_keepB (c : Cell) (req : BitVec 1) (a : BitVec 4) (h : c.n ≠ 0#2) : (cellNextB false c req a).n ≠ 0#2 := by
  obtain ⟨n, f0, f1⟩ := c
  simp only at h
  simp only [cellNextB]
  bv_decide

theorem cell_sentB (c : Cell) (req : BitVec 1) (a : BitVec 4) (hn : c.n ≠ 3#2)
    (h : (cellNextB true c req a).n ≠ 0#2) : c.n ≠ 0#2 := by
  obtain ⟨n, f0, f1⟩ := c
  simp only at hn h ⊢
  simp only [cellNextB] at h
  bv_decide

theorem sendB_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (c : Cell) (r : BitVec 1) (a : BitVec 4) :
    sendB p c r a = sendB q c r a := ite_iff h _ _

/-- One read line of the array over time (cycle, distance from the port): the cells, the core's requests, the
    request and response links, the memory behind the port, and the outstanding reads per tile; with the rules by
    which they evolve, and C1. A row is such a line for X, a column for W. -/
structure ReadChainB where
  mem : Nat → Nat → BitVec 16
  cell : Nat → Nat → Cell
  req : Nat → Nat → BitVec 1
  addr : Nat → Nat → BitVec 4
  lq : Nat → Nat → Flit (BitVec 4)
  lr : Nat → Nat → Flit (BitVec 16)
  q : Nat → Nat → List Nat
  cell0 : ∀ k, cell 0 k = ⟨0, 0, 0⟩
  cellS : ∀ t k, cell (t + 1) k = cellNextB (decide (t % 4 = 0)) (cell t k) (req t k) (addr t k)
  lq0 : ∀ j, (lq 0 j).valid = 0#1
  lqE : ∀ t, (lq t 4).valid = 0#1
  lqS : ∀ t j, j < 4 → lq (t + 1) j = merge (sendB (t % 4 = 0) (cell t j) (req t j) (addr t j)) (lq t (j + 1))
  lr0 : ∀ j, (lr 0 j).valid = 0#1
  lrP : ∀ t, lr (t + 1) 0 = ⟨(lq t 0).valid, (lq t 0).hop, mem (lq t 0).hop.toNat (lq t 0).pay.toNat⟩
  lrS : ∀ t j, lr (t + 1) (j + 1) = fwd (lr t j)
  q0 : ∀ k, q 0 k = []
  qS : ∀ t k, q (t + 1) k = (if (lr t k).valid = 1#1 ∧ (lr t k).hop = 0#2 then (q t k).tail else q t k) ++
    (if req t k = 1#1 then [(addr t k).toNat] else [])
  c1 : ∀ t k, k < 4 → (q t k).length ≤ 2

def ReadChainB.toMerge (ch : ReadChainB) : MergeChain (BitVec 4) :=
  { send := fun t k => sendB (t % 4 = 0) (ch.cell t k) (ch.req t k) (ch.addr t k), link := ch.lq,
    slot := fun t k h => by simp [sendB, h], init := ch.lq0, last := ch.lqE, next := ch.lqS }

def ReadChainB.toSplit (ch : ReadChainB) : SplitChain (BitVec 16) :=
  { resp := fun t => ⟨(ch.lq t 0).valid, (ch.lq t 0).hop, ch.mem (ch.lq t 0).hop.toNat (ch.lq t 0).pay.toNat⟩,
    link := ch.lr, init := ch.lr0, port := ch.lrP, next := ch.lrS }

/-- The request whose response reaches the tile at distance `k` in cycle `u`: what it sent `2k + 2` cycles before. -/
def ReadChainB.arr (ch : ReadChainB) (u k : Nat) : Option (BitVec 4) :=
  if 2 * k + 2 ≤ u then sendB ((u - (2 * k + 2)) % 4 = 0) (ch.cell (u - (2 * k + 2)) k) (ch.req (u - (2 * k + 2)) k) (ch.addr (u - (2 * k + 2)) k) else none

/-- **The round trip is a delay line of `2k + 2` cycles**, and the response carries the word at the address sent. -/
theorem ReadChainB.rd_event (ch : ReadChainB) (u k : Nat) (hk : k < 4) :
    tileEv (ch.lr u k) = (ch.arr u k).map (fun a => ch.mem k a.toNat) := by
  by_cases h1 : u ≤ k
  · have hv : (ch.lr u k).valid = 0#1 := ch.toSplit.early u k h1
    have : ¬ (2 * k + 2 ≤ u) := by omega
    simp [tileEv, ReadChainB.arr, hv, this]
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 + k := ⟨u - 1 - k, by omega⟩
    have e : tileEv (ch.lr (v + 1 + k) k) = portEv (ch.toSplit.resp v) k := ch.toSplit.arrive v k
    have e2 : portEv (ch.toSplit.resp v) k = (portEv (ch.lq v 0) k).map (fun a => ch.mem k a.toNat) :=
      portEv_map (ch.lq v 0) (fun h a => ch.mem h a.toNat) k
    rw [e, e2]
    by_cases h2 : v ≤ k
    · have : portEv (ch.lq v 0) k = none := ch.toMerge.early v k h2
      have h3 : ¬ (2 * k + 2 ≤ v + 1 + k) := by omega
      simp [this, ReadChainB.arr, h3]
    · obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 + k := ⟨v - 1 - k, by omega⟩
      have : portEv (ch.lq (w + 1 + k) 0) k = sendB (w % 4 = 0) (ch.cell w k) (ch.req w k) (ch.addr w k) := ch.toMerge.arrive w k hk
      have h3 : w + 1 + k + 1 + k - (2 * k + 2) = w := by omega
      rw [this, ReadChainB.arr, if_pos (by omega), h3]

def ReadChainB.arrN (ch : ReadChainB) (k u : Nat) : Option Nat := (ch.arr u k).map BitVec.toNat

/-- The requests of a tile that are on their way: the responses due in the next `2k + 2` cycles, in that order. -/
def ReadChainB.infl (ch : ReadChainB) (t k : Nat) : List Nat := (List.range' t (2 * k + 2)).filterMap (ch.arrN k)

def ReadChainB.rest (ch : ReadChainB) (t k : Nat) : List Nat := (List.range' (t + 1) (2 * k + 1)).filterMap (ch.arrN k)

theorem ReadChainB.infl_head (ch : ReadChainB) (t k : Nat) : ch.infl t k = (ch.arrN k t).toList ++ ch.rest t k := by
  unfold ReadChainB.infl ReadChainB.rest
  rw [show 2 * k + 2 = (2 * k + 1) + 1 from rfl, List.range'_succ, List.filterMap_cons]
  cases ch.arrN k t <;> simp

theorem ReadChainB.infl_next (ch : ReadChainB) (t k : Nat) :
    ch.infl (t + 1) k = ch.rest t k ++ ((sendB (t % 4 = 0) (ch.cell t k) (ch.req t k) (ch.addr t k)).map BitVec.toNat).toList := by
  unfold ReadChainB.infl ReadChainB.rest
  rw [show 2 * k + 2 = (2 * k + 1) + 1 from rfl, List.range'_concat, List.filterMap_append]
  congr 1
  have h1 : 2 * k + 2 ≤ t + 1 + 1 * (2 * k + 1) := by omega
  have h2 : t + 1 + 1 * (2 * k + 1) - (2 * k + 2) = t := by omega
  rw [List.filterMap_cons, List.filterMap_nil]
  simp only [ReadChainB.arrN, ReadChainB.arr]
  rw [if_pos h1, h2]
  cases sendB (t % 4 = 0) (ch.cell t k) (ch.req t k) (ch.addr t k) <;> rfl

/-- **Matching**: a tile's outstanding reads are its requests on the way, then its waiting requests. -/
theorem ReadChainB.inv (ch : ReadChainB) (k : Nat) (hk : k < 4) :
    ∀ t, ch.q t k = ch.infl t k ++ (ch.cell t k).fifo ∧ (ch.cell t k).n ≠ 3#2 := by
  intro t
  induction t with
  | zero =>
    rw [ch.q0, ch.cell0]
    refine ⟨?_, by decide⟩
    have : ch.infl 0 k = [] := by
      unfold ReadChainB.infl
      rw [List.filterMap_eq_nil_iff]
      intro u hu
      have := List.mem_range'_1.mp hu
      have h3 : ¬ (2 * k + 2 ≤ u) := by omega
      simp [ReadChainB.arrN, ReadChainB.arr, h3]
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
        rw [if_neg c]; simp [ReadChainB.arrN, ha]
      | some a =>
        rw [ha] at ev
        have c : (ch.lr t k).valid = 1#1 ∧ (ch.lr t k).hop = 0#2 := by
          by_cases c : (ch.lr t k).valid = 1#1 ∧ (ch.lr t k).hop = 0#2
          · exact c
          · rw [if_neg c] at ev; exact absurd ev (by simp)
        rw [if_pos c]; simp [ReadChainB.arrN, ha]
    have hq' : ch.q (t + 1) k =
        ch.rest t k ++ ((ch.cell t k).fifo ++ (if ch.req t k = 1#1 then [(ch.addr t k).toNat] else [])) := by
      rw [ch.qS, pop, List.append_assoc]
    have hlen : ((ch.cell t k).fifo ++ (if ch.req t k = 1#1 then [(ch.addr t k).toNat] else [])).length ≤ 2 := by
      have := ch.c1 (t + 1) k hk
      rw [hq', List.length_append] at this; omega
    obtain ⟨e, hn'⟩ := cell_stepB (t % 4 = 0) (ch.cell t k) (ch.req t k) (ch.addr t k) hn hlen
    rw [ch.cellS]
    refine ⟨?_, hn'⟩
    rw [hq', e, ch.infl_next, List.append_assoc]

/-- A response to the core answers the tile's oldest outstanding read, with that word of its memory. -/
theorem ReadChainB.safe (ch : ReadChainB) (k : Nat) (hk : k < 4) (t : Nat)
    (hv : (ch.lr t k).valid = 1#1 ∧ (ch.lr t k).hop = 0#2) :
    ∃ a rest, ch.q t k = a :: rest ∧ (ch.lr t k).pay = ch.mem k a := by
  have ev := ch.rd_event t k hk
  unfold tileEv at ev; rw [if_pos hv] at ev
  cases ha : ch.arr t k with
  | none => rw [ha] at ev; exact absurd ev (by simp)
  | some a =>
    rw [ha] at ev
    refine ⟨a.toNat, ch.rest t k ++ (ch.cell t k).fifo, ?_, by simpa using ev⟩
    rw [(ch.inv k hk t).1, ch.infl_head]; simp [ReadChainB.arrN, ha]

theorem ReadChainB.arr_valid (ch : ReadChainB) (k : Nat) (hk : k < 4) (u : Nat) (a : BitVec 4)
    (ha : ch.arr u k = some a) : (ch.lr u k).valid = 1#1 ∧ (ch.lr u k).hop = 0#2 := by
  have ev := ch.rd_event u k hk
  rw [ha] at ev; unfold tileEv at ev
  by_cases c : (ch.lr u k).valid = 1#1 ∧ (ch.lr u k).hop = 0#2
  · exact c
  · rw [if_neg c] at ev; exact absurd ev (by simp)

/-- A waiting request stays until the next slot cycle. -/
theorem ReadChainB.hold (ch : ReadChainB) (k t : Nat) (h : (ch.cell t k).n ≠ 0#2) :
    ∀ i, (∀ j, j < i → (t + j) % 4 ≠ 0) → (ch.cell (t + i) k).n ≠ 0#2 := by
  intro i
  induction i with
  | zero => intro _; exact h
  | succ i ih =>
    intro hj
    have hi := ih (fun j hji => hj j (by omega))
    have ns : decide ((t + i) % 4 = 0) = false := decide_eq_false (hj i (by omega))
    rw [show t + (i + 1) = (t + i) + 1 from rfl, ch.cellS, ns]
    exact cell_keepB _ _ _ hi

theorem ReadChainB.live (ch : ReadChainB) (k : Nat) (hk : k < 4) (t : Nat) :
    ∃ u, t ≤ u ∧ u < t + 11 ∧ (ch.q u k = [] ∨ ((ch.lr u k).valid = 1#1 ∧ (ch.lr u k).hop = 0#2)) := by
  by_cases hi : ch.infl t k = []
  · by_cases hf : (ch.cell t k).n = 0#2
    · refine ⟨t, Nat.le_refl t, by omega, Or.inl ?_⟩
      rw [(ch.inv k hk t).1, hi, (fifo_nil _).mpr hf]; rfl
    · by_cases h1 : t % 4 = 1
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have hs : t' % 4 = 0 := by omega
        have hc := ch.cellS t' k
        rw [decide_eq_true hs] at hc
        rw [hc] at hf
        have hn := cell_sentB _ _ _ (ch.inv k hk t').2 hf
        have ha : ch.arr (t' + (2 * k + 2)) k = some (ch.cell t' k).f0 := by
          rw [ReadChainB.arr, if_pos (by omega), Nat.add_sub_cancel]; simp [sendB, hs, hn]
        exact ⟨t' + (2 * k + 2), by omega, by omega, Or.inr (ch.arr_valid k hk _ _ ha)⟩
      · obtain ⟨i, hi4, hs, hns⟩ : ∃ i, i < 3 ∧ (t + i) % 4 = 0 ∧ ∀ j, j < i → (t + j) % 4 ≠ 0 :=
          ⟨(4 - t % 4) % 4, by omega, by omega, fun j hj => by omega⟩
        have hn := ch.hold k t hf i hns
        have ha : ch.arr (t + i + (2 * k + 2)) k = some (ch.cell (t + i) k).f0 := by
          rw [ReadChainB.arr, if_pos (by omega), Nat.add_sub_cancel]; simp [sendB, hs, hn]
        exact ⟨t + i + (2 * k + 2), by omega, by omega, Or.inr (ch.arr_valid k hk _ _ ha)⟩
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hi
    obtain ⟨u, hu, hau⟩ := List.mem_filterMap.mp ha
    have hr := List.mem_range'_1.mp hu
    cases hb : ch.arr u k with
    | none => simp [ReadChainB.arrN, hb] at hau
    | some b => exact ⟨u, hr.1, by omega, Or.inr (ch.arr_valid k hk u b hb)⟩

/-- A fact about the circuit's `next` or `out`: unfold the netlist and decide it by bit-blasting. -/
macro "circB" : tactic => `(tactic| (
  simp only [D00cd25fc2e_Circuit.out, D00cd25fc2e_Circuit.next, cmpEq_uu] at *
  try spire_unfold
  all_goals bv_decide))

def xcellB (s : State) : Cell := ⟨s.x_n, s.x_f0, s.x_f1⟩
def wcellB (s : State) : Cell := ⟨s.w_n, s.w_f0, s.w_f1⟩

theorem next_phB (s : State) (i : Inputs) : (next s i).ph = s.ph + 1#2 := by circB

theorem xcell_nextB (s : State) (i : Inputs) :
    xcellB (next s i) = cellNextB (decide (s.ph = 0#2)) (xcellB s) i.c_rda_req i.c_rda_addr := by
  apply Cell.eq_of
  · show (next s i).x_n = _
    simp only [cellNextB, xcellB]; circB
  · show (next s i).x_f0 = _
    simp only [cellNextB, xcellB]; circB
  · show (next s i).x_f1 = _
    simp only [cellNextB, xcellB]; circB

theorem wcell_nextB (s : State) (i : Inputs) :
    wcellB (next s i) = cellNextB (decide (s.ph = 0#2)) (wcellB s) i.c_rdw_req i.c_rdw_addr := by
  apply Cell.eq_of
  · show (next s i).w_n = _
    simp only [cellNextB, wcellB]; circB
  · show (next s i).w_f0 = _
    simp only [cellNextB, wcellB]; circB
  · show (next s i).w_f1 = _
    simp only [cellNextB, wcellB]; circB

theorem out_xqB (s : State) (i : Inputs) :
    (⟨(out s i).xq_o_valid, (out s i).xq_o_hop, (out s i).xq_o_addr⟩ : Flit (BitVec 4)) =
      merge (sendB (s.ph = 0#2) (xcellB s) i.c_rda_req i.c_rda_addr) ⟨i.xq_i_valid, i.xq_i_hop, i.xq_i_addr⟩ := by
  by_cases h : s.ph = 0#2 ∧ s.x_n ≠ 0#2
  · have h1 : (out s i).xq_o_valid = 1#1 := by circB
    have h2 : (out s i).xq_o_hop = 0#2 := by circB
    have h3 : (out s i).xq_o_addr = s.x_f0 := by circB
    have e : sendB (s.ph = 0#2) (xcellB s) i.c_rda_req i.c_rda_addr = some s.x_f0 := by
      simp [sendB, xcellB, h.1, h.2]
    rw [e, h1, h2, h3]; rfl
  · by_cases h' : s.ph = 0#2 ∧ i.c_rda_req = 1#1
    · have h1 : (out s i).xq_o_valid = 1#1 := by circB
      have h2 : (out s i).xq_o_hop = 0#2 := by circB
      have h3 : (out s i).xq_o_addr = i.c_rda_addr := by circB
      have hz : s.x_n = 0#2 := Classical.byContradiction (fun z => h ⟨h'.1, z⟩)
      have e : sendB (s.ph = 0#2) (xcellB s) i.c_rda_req i.c_rda_addr = some i.c_rda_addr := by
        simp [sendB, xcellB, h'.1, h'.2, hz]
      rw [e, h1, h2, h3]; rfl
    · have h1 : (out s i).xq_o_valid = i.xq_i_valid := by circB
      have h2 : (out s i).xq_o_hop = i.xq_i_hop + 1 := by circB
      have h3 : (out s i).xq_o_addr = i.xq_i_addr := by circB
      have e : sendB (s.ph = 0#2) (xcellB s) i.c_rda_req i.c_rda_addr = none := by
        by_cases p : s.ph = 0#2
        · have hz : s.x_n = 0#2 := Classical.byContradiction (fun z => h ⟨p, z⟩)
          have hr : ¬ i.c_rda_req = 1#1 := fun r => h' ⟨p, r⟩
          simp [sendB, xcellB, p, hz, hr]
        · simp [sendB, p]
      rw [e, h1, h2, h3]; rfl

theorem out_wqB (s : State) (i : Inputs) :
    (⟨(out s i).wq_o_valid, (out s i).wq_o_hop, (out s i).wq_o_addr⟩ : Flit (BitVec 4)) =
      merge (sendB (s.ph = 0#2) (wcellB s) i.c_rdw_req i.c_rdw_addr) ⟨i.wq_i_valid, i.wq_i_hop, i.wq_i_addr⟩ := by
  by_cases h : s.ph = 0#2 ∧ s.w_n ≠ 0#2
  · have h1 : (out s i).wq_o_valid = 1#1 := by circB
    have h2 : (out s i).wq_o_hop = 0#2 := by circB
    have h3 : (out s i).wq_o_addr = s.w_f0 := by circB
    have e : sendB (s.ph = 0#2) (wcellB s) i.c_rdw_req i.c_rdw_addr = some s.w_f0 := by
      simp [sendB, wcellB, h.1, h.2]
    rw [e, h1, h2, h3]; rfl
  · by_cases h' : s.ph = 0#2 ∧ i.c_rdw_req = 1#1
    · have h1 : (out s i).wq_o_valid = 1#1 := by circB
      have h2 : (out s i).wq_o_hop = 0#2 := by circB
      have h3 : (out s i).wq_o_addr = i.c_rdw_addr := by circB
      have hz : s.w_n = 0#2 := Classical.byContradiction (fun z => h ⟨h'.1, z⟩)
      have e : sendB (s.ph = 0#2) (wcellB s) i.c_rdw_req i.c_rdw_addr = some i.c_rdw_addr := by
        simp [sendB, wcellB, h'.1, h'.2, hz]
      rw [e, h1, h2, h3]; rfl
    · have h1 : (out s i).wq_o_valid = i.wq_i_valid := by circB
      have h2 : (out s i).wq_o_hop = i.wq_i_hop + 1 := by circB
      have h3 : (out s i).wq_o_addr = i.wq_i_addr := by circB
      have e : sendB (s.ph = 0#2) (wcellB s) i.c_rdw_req i.c_rdw_addr = none := by
        by_cases p : s.ph = 0#2
        · have hz : s.w_n = 0#2 := Classical.byContradiction (fun z => h ⟨p, z⟩)
          have hr : ¬ i.c_rdw_req = 1#1 := fun r => h' ⟨p, r⟩
          simp [sendB, wcellB, p, hz, hr]
        · simp [sendB, p]
      rw [e, h1, h2, h3]; rfl

theorem out_xrB (s : State) (i : Inputs) :
    (⟨(out s i).xr_o_valid, (out s i).xr_o_hop, (out s i).xr_o_data⟩ : Flit (BitVec 16)) =
      fwd ⟨i.xr_i_valid, i.xr_i_hop, i.xr_i_data⟩ := by
  have h1 : (out s i).xr_o_valid = if i.xr_i_valid = 1#1 ∧ i.xr_i_hop ≠ 0#2 then 1#1 else 0#1 := by circB
  have h2 : (out s i).xr_o_hop = i.xr_i_hop - 1 := by circB
  have h3 : (out s i).xr_o_data = i.xr_i_data := rfl
  rw [h1, h2, h3]; rfl

theorem out_wrB (s : State) (i : Inputs) :
    (⟨(out s i).wr_o_valid, (out s i).wr_o_hop, (out s i).wr_o_data⟩ : Flit (BitVec 16)) =
      fwd ⟨i.wr_i_valid, i.wr_i_hop, i.wr_i_data⟩ := by
  have h1 : (out s i).wr_o_valid = if i.wr_i_valid = 1#1 ∧ i.wr_i_hop ≠ 0#2 then 1#1 else 0#1 := by circB
  have h2 : (out s i).wr_o_hop = i.wr_i_hop - 1 := by circB
  have h3 : (out s i).wr_o_data = i.wr_i_data := rfl
  rw [h1, h2, h3]; rfl

theorem out_ywB (s : State) (i : Inputs) :
    (⟨(out s i).yw_o_valid, (out s i).yw_o_hop, ((out s i).yw_o_addr, (out s i).yw_o_data)⟩ :
        Flit (BitVec 4 × BitVec 44)) =
      merge (takeOf (s.ph = 0#2) i.c_wr_valid i.c_wr_addr i.c_wr_data)
        ⟨i.yw_i_valid, i.yw_i_hop, (i.yw_i_addr, i.yw_i_data)⟩ := by
  by_cases h : s.ph = 0#2 ∧ i.c_wr_valid = 1#1
  · have h1 : (out s i).yw_o_valid = 1#1 := by circB
    have h2 : (out s i).yw_o_hop = 0#2 := by circB
    have h3 : (out s i).yw_o_addr = i.c_wr_addr := by circB
    have h4 : (out s i).yw_o_data = i.c_wr_data := by circB
    have e : takeOf (s.ph = 0#2) i.c_wr_valid i.c_wr_addr i.c_wr_data = some (i.c_wr_addr, i.c_wr_data) := if_pos h
    rw [e, h1, h2, h3, h4]; rfl
  · have h1 : (out s i).yw_o_valid = i.yw_i_valid := by circB
    have h2 : (out s i).yw_o_hop = i.yw_i_hop + 1 := by circB
    have h3 : (out s i).yw_o_addr = i.yw_i_addr := by circB
    have h4 : (out s i).yw_o_data = i.yw_i_data := by circB
    have e : takeOf (s.ph = 0#2) i.c_wr_valid i.c_wr_addr i.c_wr_data = none := if_neg h
    rw [e, h1, h2, h3, h4]; rfl

theorem out_rda_validB (s : State) (i : Inputs) :
    (out s i).c_rda_valid = if i.xr_i_valid = 1#1 ∧ i.xr_i_hop = 0#2 then 1#1 else 0#1 := by circB
theorem out_rdw_validB (s : State) (i : Inputs) :
    (out s i).c_rdw_valid = if i.wr_i_valid = 1#1 ∧ i.wr_i_hop = 0#2 then 1#1 else 0#1 := by circB
theorem out_rda_dataB (s : State) (i : Inputs) : (out s i).c_rda_data = i.xr_i_data := rfl
theorem out_rdw_dataB (s : State) (i : Inputs) : (out s i).c_rdw_data = i.wr_i_data := rfl
theorem out_wr_readyB (s : State) (i : Inputs) : (out s i).c_wr_ready = if s.ph = 0#2 then 1#1 else 0#1 := by circB

section
variable (xmem wmem : Mem) (env : Nat → Nat → Nat → CoreOut)

/-- The grid of starting-point routers at cycle `t`, and what router `(r, c)` reads and drives in that cycle. -/
abbrev GB (t : Nat) : Grid State := run D00cd25fc2e_Circuit.machine xmem wmem env t
abbrev IB (t r c : Nat) : Inputs := routerIn (GB xmem wmem env t) (env t) r c
abbrev OB (t r c : Nat) : Outputs := out ((GB xmem wmem env t).s r c) (IB xmem wmem env t r c)

theorem s_succB (t r c : Nat) :
    (GB xmem wmem env (t + 1)).s r c = next ((GB xmem wmem env t).s r c) (IB xmem wmem env t r c) := rfl

/-- All routers count the same phase: the cycle number modulo 4. -/
theorem ph_eqB (r c : Nat) : ∀ t, ((GB xmem wmem env t).s r c).ph = BitVec.ofNat 2 t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [s_succB, next_phB, ih, BitVec.ofNat_add]

theorem slot_iffB (t r c : Nat) : ((GB xmem wmem env t).s r c).ph = 0#2 ↔ t % 4 = 0 := by
  rw [ph_eqB]; exact ph_zero t

theorem rin_xqB (t r c : Nat) :
    (⟨(IB xmem wmem env t r c).xq_i_valid, (IB xmem wmem env t r c).xq_i_hop, (IB xmem wmem env t r c).xq_i_addr⟩ :
        Flit (BitVec 4)) = pad ((GB xmem wmem env t).xq r) zq (c + 1) := rfl

theorem rin_wqB (t r c : Nat) :
    (⟨(IB xmem wmem env t r c).wq_i_valid, (IB xmem wmem env t r c).wq_i_hop, (IB xmem wmem env t r c).wq_i_addr⟩ :
        Flit (BitVec 4)) = pad (fun j => (GB xmem wmem env t).wq j c) zq (r + 1) := rfl

theorem rin_xrB (t r c : Nat) :
    (⟨(IB xmem wmem env t r c).xr_i_valid, (IB xmem wmem env t r c).xr_i_hop, (IB xmem wmem env t r c).xr_i_data⟩ :
        Flit (BitVec 16)) = (GB xmem wmem env t).xr r c := rfl

theorem rin_wrB (t r c : Nat) :
    (⟨(IB xmem wmem env t r c).wr_i_valid, (IB xmem wmem env t r c).wr_i_hop, (IB xmem wmem env t r c).wr_i_data⟩ :
        Flit (BitVec 16)) = (GB xmem wmem env t).wr r c := rfl

theorem rin_ywB (t r j : Nat) (hj : j < 4) :
    (⟨(IB xmem wmem env t r (3 - j)).yw_i_valid, (IB xmem wmem env t r (3 - j)).yw_i_hop,
        ((IB xmem wmem env t r (3 - j)).yw_i_addr, (IB xmem wmem env t r (3 - j)).yw_i_data)⟩ :
        Flit (BitVec 4 × BitVec 44)) = pad (fun j => (GB xmem wmem env t).yw r (3 - j)) zy (j + 1) := by
  have e : (⟨(IB xmem wmem env t r (3 - j)).yw_i_valid, (IB xmem wmem env t r (3 - j)).yw_i_hop,
      ((IB xmem wmem env t r (3 - j)).yw_i_addr, (IB xmem wmem env t r (3 - j)).yw_i_data)⟩ :
      Flit (BitVec 4 × BitVec 44)) = (if 0 < 3 - j then (GB xmem wmem env t).yw r (3 - j - 1) else zy) := rfl
  rw [e]
  by_cases h : j + 1 < 4
  · rw [pad_lt h, if_pos (by omega), show 3 - j - 1 = 3 - (j + 1) by omega]
  · rw [pad_ge h, if_neg (by omega)]

theorem rda_iffB (t r c : Nat) : (OB xmem wmem env t r c).c_rda_valid = 1#1 ↔
    ((GB xmem wmem env t).xr r c).valid = 1#1 ∧ ((GB xmem wmem env t).xr r c).hop = 0#2 := by
  rw [out_rda_validB]; exact ite_one _

theorem rdw_iffB (t r c : Nat) : (OB xmem wmem env t r c).c_rdw_valid = 1#1 ↔
    ((GB xmem wmem env t).wr r c).valid = 1#1 ∧ ((GB xmem wmem env t).wr r c).hop = 0#2 := by
  rw [out_rdw_validB]; exact ite_one _

theorem rdy_iffB (t r c : Nat) : (OB xmem wmem env t r c).c_wr_ready = 1#1 ↔ t % 4 = 0 := by
  rw [out_wr_readyB]; exact (ite_one _).trans (slot_iffB xmem wmem env t r c)

end

section
variable (xmem wmem : Mem) (env : Nat → Nat → Nat → CoreOut)

/-- Row `r` toward the X port: the tile at distance `k` is the one in column `k`. -/
def xChainB (hc1 : KeepsC1 D00cd25fc2e_Circuit.machine xmem wmem env) (r : Nat) (hr : r < 4) : ReadChainB where
  mem := fun k a => xmem r k a
  cell := fun t k => xcellB ((GB xmem wmem env t).s r k)
  req := fun t k => (env t r k).rda_req
  addr := fun t k => (env t r k).rda_addr
  lq := fun t j => pad ((GB xmem wmem env t).xq r) zq j
  lr := fun t j => (GB xmem wmem env t).xr r j
  q := fun t k => (GB xmem wmem env t).qa r k
  cell0 := fun _ => rfl
  cellS := fun t k => by
    have h := xcell_nextB ((GB xmem wmem env t).s r k) (IB xmem wmem env t r k)
    have e : decide (((GB xmem wmem env t).s r k).ph = 0#2) = decide (t % 4 = 0) :=
      decide_eq_decide.mpr (slot_iffB xmem wmem env t r k)
    rw [e] at h
    exact h
  lq0 := fun j => by
    show (pad ((GB xmem wmem env 0).xq r) zq j).valid = 0#1
    by_cases h : j < 4
    · rw [pad_lt h]; rfl
    · rw [pad_ge h]; rfl
  lqE := fun t => by
    show (pad ((GB xmem wmem env t).xq r) zq 4).valid = 0#1
    rw [pad_ge (by decide)]; rfl
  lqS := fun t j hj => by
    have h := out_xqB ((GB xmem wmem env t).s r j) (IB xmem wmem env t r j)
    rw [sendB_congr (slot_iffB xmem wmem env t r j), rin_xqB] at h
    show pad ((GB xmem wmem env (t + 1)).xq r) zq j = _
    rw [pad_lt hj]
    exact h
  lr0 := fun _ => rfl
  lrP := fun _ => rfl
  lrS := fun t j => by
    have h := out_xrB ((GB xmem wmem env t).s r j) (IB xmem wmem env t r j)
    rw [rin_xrB] at h
    exact h
  q0 := fun _ => rfl
  qS := fun t k => by
    show (if (OB xmem wmem env t r k).c_rda_valid = 1#1 then ((GB xmem wmem env t).qa r k).tail
      else (GB xmem wmem env t).qa r k) ++ _ = _
    rw [ite_iff (rda_iffB xmem wmem env t r k)]
  c1 := fun t k hk => (hc1 t r k hr hk).1

/-- Column `c` toward the W port: the tile at distance `k` is the one in row `k`. -/
def wChainB (hc1 : KeepsC1 D00cd25fc2e_Circuit.machine xmem wmem env) (c : Nat) (hc : c < 4) : ReadChainB where
  mem := fun k a => wmem k c a
  cell := fun t k => wcellB ((GB xmem wmem env t).s k c)
  req := fun t k => (env t k c).rdw_req
  addr := fun t k => (env t k c).rdw_addr
  lq := fun t j => pad (fun j => (GB xmem wmem env t).wq j c) zq j
  lr := fun t j => (GB xmem wmem env t).wr j c
  q := fun t k => (GB xmem wmem env t).qw k c
  cell0 := fun _ => rfl
  cellS := fun t k => by
    have h := wcell_nextB ((GB xmem wmem env t).s k c) (IB xmem wmem env t k c)
    have e : decide (((GB xmem wmem env t).s k c).ph = 0#2) = decide (t % 4 = 0) :=
      decide_eq_decide.mpr (slot_iffB xmem wmem env t k c)
    rw [e] at h
    exact h
  lq0 := fun j => by
    show (pad (fun j => (GB xmem wmem env 0).wq j c) zq j).valid = 0#1
    by_cases h : j < 4
    · rw [pad_lt h]; rfl
    · rw [pad_ge h]; rfl
  lqE := fun t => by
    show (pad (fun j => (GB xmem wmem env t).wq j c) zq 4).valid = 0#1
    rw [pad_ge (by decide)]; rfl
  lqS := fun t j hj => by
    have h := out_wqB ((GB xmem wmem env t).s j c) (IB xmem wmem env t j c)
    rw [sendB_congr (slot_iffB xmem wmem env t j c), rin_wqB] at h
    show pad (fun j => (GB xmem wmem env (t + 1)).wq j c) zq j = _
    rw [pad_lt hj]
    exact h
  lr0 := fun _ => rfl
  lrP := fun _ => rfl
  lrS := fun t j => by
    have h := out_wrB ((GB xmem wmem env t).s j c) (IB xmem wmem env t j c)
    rw [rin_wrB] at h
    exact h
  q0 := fun _ => rfl
  qS := fun t k => by
    show (if (OB xmem wmem env t k c).c_rdw_valid = 1#1 then ((GB xmem wmem env t).qw k c).tail
      else (GB xmem wmem env t).qw k c) ++ _ = _
    rw [ite_iff (rdw_iffB xmem wmem env t k c)]
  c1 := fun t k hk => (hc1 t k c hk hc).2

/-- Row `r` toward the Y port: the tile at distance `k` is the one in column `3 - k`. -/
def yChainB (r : Nat) : WriteChain where
  take := fun t k => takeOf (t % 4 = 0) (env t r (3 - k)).wr_valid (env t r (3 - k)).wr_addr (env t r (3 - k)).wr_data
  link := fun t j => pad (fun j => (GB xmem wmem env t).yw r (3 - j)) zy j
  acc := fun t k => (GB xmem wmem env t).acc r (3 - k)
  del := fun t k => (GB xmem wmem env t).del r (3 - k)
  slot := fun _ _ h => if_neg (fun x => h x.1)
  link0 := fun j => by
    show (pad (fun j => (GB xmem wmem env 0).yw r (3 - j)) zy j).valid = 0#1
    by_cases h : j < 4
    · rw [pad_lt h]; rfl
    · rw [pad_ge h]; rfl
  linkE := fun t => by
    show (pad (fun j => (GB xmem wmem env t).yw r (3 - j)) zy 4).valid = 0#1
    rw [pad_ge (by decide)]; rfl
  linkS := fun t j hj => by
    have h := out_ywB ((GB xmem wmem env t).s r (3 - j)) (IB xmem wmem env t r (3 - j))
    rw [takeOf_congr (slot_iffB xmem wmem env t r (3 - j)), rin_ywB xmem wmem env t r j hj] at h
    show pad (fun j => (GB xmem wmem env (t + 1)).yw r (3 - j)) zy j = _
    rw [pad_lt hj]
    exact h
  acc0 := fun _ => rfl
  del0 := fun _ => rfl
  accS := fun t k => by
    show (GB xmem wmem env t).acc r (3 - k) ++ (if (env t r (3 - k)).wr_valid = 1#1 ∧
      (OB xmem wmem env t r (3 - k)).c_wr_ready = 1#1 then [((env t r (3 - k)).wr_addr.toNat, (env t r (3 - k)).wr_data)]
      else []) = _
    rw [logOf_takeOf]
    exact congrArg _ (ite_iff ((and_congr Iff.rfl (rdy_iffB xmem wmem env t r (3 - k))).trans And.comm) _ _)
  delS := fun t k hk => by
    show (GB xmem wmem env t).del r (3 - k) ++ (if ((GB xmem wmem env t).yw r 3).valid = 1#1 ∧
      ((GB xmem wmem env t).yw r 3).hop.toNat + (3 - k) = 3 then
      [(((GB xmem wmem env t).yw r 3).pay.1.toNat, ((GB xmem wmem env t).yw r 3).pay.2)] else []) = _
    have e0 : pad (fun j => (GB xmem wmem env t).yw r (3 - j)) zy 0 = (GB xmem wmem env t).yw r 3 := rfl
    rw [logOf_portEv, e0]
    exact congrArg _ (ite_iff (and_congr Iff.rfl ⟨fun h => by omega, fun h => by omega⟩) _ _)

end

theorem tile_okB (xmem wmem : Mem) (env : Nat → Nat → Nat → CoreOut)
    (hc1 : KeepsC1 D00cd25fc2e_Circuit.machine xmem wmem env) (r c : Nat) (hr : r < 4) (hc : c < 4) :
    TileOK 11 4 D00cd25fc2e_Circuit.machine xmem wmem env r c where
  rda_safe := fun t hv => (xChainB xmem wmem env hc1 r hr).safe c hc t ((rda_iffB xmem wmem env t r c).mp hv)
  rdw_safe := fun t hv => (wChainB xmem wmem env hc1 c hc).safe r hr t ((rdw_iffB xmem wmem env t r c).mp hv)
  rda_live := fun t => by
    obtain ⟨u, h1, h2, h3⟩ := (xChainB xmem wmem env hc1 r hr).live c hc t
    exact ⟨u, h1, h2, h3.imp id (rda_iffB xmem wmem env u r c).mpr⟩
  rdw_live := fun t => by
    obtain ⟨u, h1, h2, h3⟩ := (wChainB xmem wmem env hc1 c hc).live r hr t
    exact ⟨u, h1, h2, h3.imp id (rdw_iffB xmem wmem env u r c).mpr⟩
  wr_live := fun t =>
    ⟨4 * ((t + 3) / 4), by omega, by omega, (rdy_iffB xmem wmem env _ r c).mpr (Nat.mul_mod_right 4 _)⟩
  wr_safe := fun t => by
    have h : (GB xmem wmem env t).del r (3 - (3 - c)) <+: (GB xmem wmem env t).acc r (3 - (3 - c)) :=
      (yChainB xmem wmem env r).safe (3 - c) (by omega) t
    rw [show 3 - (3 - c) = c by omega] at h
    exact h
  wr_done := fun t => by
    have h : (GB xmem wmem env t).acc r (3 - (3 - c)) <+: (GB xmem wmem env (t + 4)).del r (3 - (3 - c)) :=
      (yChainB xmem wmem env r).done (3 - c) (by omega) t
    rw [show 3 - (3 - c) = c by omega] at h
    exact h

/-- **The starting-point router keeps the grid contractB**: every read is answered correctly and in order, a waiting
    read within 12 cycles, `wr_ready` comes within 12 cycles (in fact every 4th cycle), and every accepted write is
    stored in the Y memory within 4 cycles, for every traffic that keeps C1 and for all time. -/
theorem contractB : RouterGrid.Contract 11 4 D00cd25fc2e_Circuit.machine :=
  fun xmem wmem env hc1 r c hr hc => tile_okB xmem wmem env hc1 r c hr hc

/-- The starting point keeps the slot's statement with the window 14 (which is within the slot's cap): the window 12 at
    its own ports, and the 2 cycles of the register stage. -/
theorem golden_contract : Spec.Correct 13 D00cd25fc2e_Circuit.machine :=
  ⟨by decide, contractB.mono (by decide) (by decide)⟩

end BypProof

namespace D00cd25fc2e_Proof
open SpireSemantics Interface

theorem implements : Spec.Correct 13 D00cd25fc2e_Circuit.machine :=
  BypProof.golden_contract

end D00cd25fc2e_Proof
