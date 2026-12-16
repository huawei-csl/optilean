-- The composition theorem of the 4 x 4 array with one machine per tile: the router contract (C6) and, for every tile,
-- C1 and a bound on `done` under a memory system that serves each channel within the window the tile sees, give `done`
-- in every tile of the closed array, with the harness's register stage between every tile machine and its router.
-- Hand-written; imports the two slot specs and the supervisor, never a circuit.
import Spec
import CoreSpec
import Supervisor

open SpireSemantics

/-! # The closed 4 x 4 array: sixteen tile machines behind sixteen register stages and sixteen routers

The router contract (`RouterGrid.Contract`, slot `noc_router`) is stated for an arbitrary traffic at the routers' core
ports that keeps C1. Here it is wired to sixteen machines at the cores' ports as in the testbench: a machine `mc r c`
per tile (a core with its supervisor, `Supervisor.machine`; the tiles differ in whether and when a register bit of the
core flips), each behind a register stage of the harness (`Stage`, module `core_stage`), and sixteen copies of one
router machine `mr` in the grid of `RouterGrid`. The stage registers the read requests and the read responses and holds
one write in a buffer, so no combinational path connects a tile machine and its router. Nothing is left open except the
contents of the X and W memories, one pair of matrices per tile.

`done_within` is the composition: a router that keeps its contract with a window `d_p` at its own ports, and tile
machines that each keep C1 (at most two outstanding requests per read channel, `AccelCredit.CreditLimit`) and are done
within `T r c` cycles when every channel is served within `d_p + 2` (`Supervisor.DoneBy`), give an array in which tile
`(r, c)` raises `done` within `T r c` cycles; at the first such cycle the writes the stage has accepted from the tile
hold `X · W`, and the Y port has stored them `2 * d_p` cycles later. A tile sees the window at the router's ports plus
2: one register on the way to the router and one on the way back. The slot's spec counts the window where the core
sees it, `d_r = d_p + 2` (`ArrayInstance`).

The proof is a simulation, tile by tile: a tile of the closed array is the single-core model `AccelTask.run` of its
machine under the environment `envOf` that its stage presents, and the bookkeeping at the core's ports and at the
router's ports differ only by what the stage's registers hold (`Link`). The two sides rely on each other, the router on
C1 in all cycles and C1 on a router that answers the reads correctly, so the simulation is built cycle by cycle: for
the router's guarantee in cycle `T` the traffic is cut off after `T` (`cut`), and silent stages keep C1 forever. -/
namespace RouterArray

/-- The register stage of the harness between a core and its router (module `core_stage` of the testbench), at the start
    of a cycle: the core's read requests of the previous cycle, the router's read responses of the previous cycle, and
    the one-entry write buffer. -/
structure Stage where
  rda_req : BitVec 1
  rda_addr : BitVec 4
  rdw_req : BitVec 1
  rdw_addr : BitVec 4
  rda_valid : BitVec 1
  rda_data : BitVec 16
  rdw_valid : BitVec 1
  rdw_data : BitVec 16
  full : BitVec 1
  wr_addr : BitVec 4
  wr_data : BitVec 44

/-- Reset: all registers of the stage zero, the write buffer empty. -/
def Stage.reset : Stage := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- One clock edge of a stage under what its core (`co`) and its router (`ro`) drive in this cycle. The read requests
    and the read responses are plain registers. A full buffer becomes empty when the router's `c_wr_ready` is high, an
    empty buffer takes the core's write when `wr_valid` is high, and otherwise the buffer holds. -/
def Stage.next (s : Stage) (co : CoreInterface.Outputs) (ro : Interface.Outputs) : Stage :=
  { rda_req := co.rda_req, rda_addr := co.rda_addr, rdw_req := co.rdw_req, rdw_addr := co.rdw_addr,
    rda_valid := ro.c_rda_valid, rda_data := ro.c_rda_data, rdw_valid := ro.c_rdw_valid, rdw_data := ro.c_rdw_data,
    full := if s.full = 1#1 then (if ro.c_wr_ready = 1#1 then 0#1 else 1#1) else co.wr_valid,
    wr_addr := if s.full = 0#1 ∧ co.wr_valid = 1#1 then co.wr_addr else s.wr_addr,
    wr_data := if s.full = 0#1 ∧ co.wr_valid = 1#1 then co.wr_data else s.wr_data }

section
variable {σr σc : Type} (mr : Machine Interface.Inputs Interface.Outputs σr)
  (mc : Nat → Nat → Machine CoreInterface.Inputs CoreInterface.Outputs σc)

/-- The closed array at the start of a cycle: the grid (routers, links, the bookkeeping at the routers' core ports), the
    16 core states, the 16 stages, and the bookkeeping at the cores' own ports: the outstanding reads of a core (oldest
    first) and the writes its stage accepted from it. -/
structure World (σr σc : Type) where
  g : RouterGrid.Grid σr
  cs : Nat → Nat → σc
  st : Nat → Nat → Stage
  qa : Nat → Nat → List Nat
  qw : Nat → Nat → List Nat
  acc : Nat → Nat → List (Nat × BitVec 44)

/-- The X memory from one matrix per tile (row, column). -/
def xmem (X : Nat → Nat → AccelTask.Mat) : RouterGrid.Mem := fun r c a => AccelTask.xWord (X r c) a

/-- The W memory from one matrix per tile (row, column). -/
def wmem (W : Nat → Nat → AccelTask.Mat) : RouterGrid.Mem := fun r c a => AccelTask.wWord (W r c) a

/-- What core `(r, c)` sees in this cycle: the response registers of its stage, and `wr_ready` when the write buffer is
    empty. -/
def coreIn (w : World σr σc) (r c : Nat) : CoreInterface.Inputs :=
  { rda_valid := (w.st r c).rda_valid, rda_data := (w.st r c).rda_data, rdw_valid := (w.st r c).rdw_valid,
    rdw_data := (w.st r c).rdw_data, wr_ready := if (w.st r c).full = 0#1 then 1#1 else 0#1 }

/-- What core `(r, c)` drives in this cycle. -/
def coreOut (w : World σr σc) (r c : Nat) : CoreInterface.Outputs := (mc r c).out (w.cs r c) (coreIn w r c)

/-- The traffic of a cycle: what the 16 stages drive toward their routers, the request registers and the write buffer
    (`c_wr_valid` when it is full). -/
def traffic (w : World σr σc) : Nat → Nat → RouterGrid.CoreOut := fun r c =>
  ⟨(w.st r c).rda_req, (w.st r c).rda_addr, (w.st r c).rdw_req, (w.st r c).rdw_addr, (w.st r c).full,
    (w.st r c).wr_addr, (w.st r c).wr_data⟩

/-- What router `(r, c)` drives in this cycle. -/
def routerOut (w : World σr σc) (r c : Nat) : Interface.Outputs :=
  mr.out (w.g.s r c) (RouterGrid.routerIn w.g (traffic w) r c)

/-- One clock edge of the closed array: the grid steps under the traffic of the stages, every core steps under what its
    stage shows it, every stage takes what its core and its router drive. At the core's ports a response the core sees
    removes its oldest outstanding read, a request it drives joins the queue, and a write with `wr_valid` is accepted
    when the buffer is empty. -/
def step (xm wm : RouterGrid.Mem) (w : World σr σc) : World σr σc :=
  { g := RouterGrid.step mr xm wm w.g (traffic w), cs := fun r c => (mc r c).next (w.cs r c) (coreIn w r c),
    st := fun r c => (w.st r c).next (coreOut mc w r c) (routerOut mr w r c),
    qa := fun r c => (if (w.st r c).rda_valid = 1#1 then (w.qa r c).tail else w.qa r c) ++
      (if (coreOut mc w r c).rda_req = 1#1 then [(coreOut mc w r c).rda_addr.toNat] else []),
    qw := fun r c => (if (w.st r c).rdw_valid = 1#1 then (w.qw r c).tail else w.qw r c) ++
      (if (coreOut mc w r c).rdw_req = 1#1 then [(coreOut mc w r c).rdw_addr.toNat] else []),
    acc := fun r c => w.acc r c ++ (if (coreOut mc w r c).wr_valid = 1#1 ∧ (w.st r c).full = 0#1 then
      [((coreOut mc w r c).wr_addr.toNat, (coreOut mc w r c).wr_data)] else []) }

/-- The closed array after `t` cycles, from reset, with the memories of the matrices `X` and `W`. -/
def run (X W : Nat → Nat → AccelTask.Mat) : Nat → World σr σc
  | 0 =>
    { g := RouterGrid.init mr, cs := fun r c => (mc r c).init, st := fun _ _ => Stage.reset, qa := fun _ _ => [],
      qw := fun _ _ => [], acc := fun _ _ => [] }
  | t + 1 => step mr mc (xmem X) (wmem W) (run X W t)

/-- The core of tile `(r, c)` drives `done` high in cycle `t`. -/
def DoneAt (X W : Nat → Nat → AccelTask.Mat) (t r c : Nat) : Prop := (coreOut mc (run mr mc X W t) r c).done = 1#1

/-- The Y memory a list of writes (address, word) leaves behind, oldest first: every write replaces the word at its
    address, so the last write to `a` wins, and there is no word if there is no write to `a`. -/
def ymem (l : List (Nat × BitVec 44)) (a : Nat) : Option (BitVec 44) :=
  l.foldl (fun y p => if a = p.1 then some p.2 else y) none

end

/-- Tile `(r, c)` is done within `T r c` cycles. At its first `done` cycle `t` the writes its stage has accepted from
    the tile machine hold `X · W`, the Y port has stored all of them by cycle `t + dy`, and the Y port never stores
    anything else or out of order. -/
def DoneWithin {σr σc : Type} (T : Nat → Nat → Nat) (dy : Nat) (mr : Machine Interface.Inputs Interface.Outputs σr)
    (mc : Nat → Nat → Machine CoreInterface.Inputs CoreInterface.Outputs σc) : Prop :=
  ∀ X W r c, r < 4 → c < 4 → ∃ t, t ≤ T r c ∧ DoneAt mr mc X W t r c ∧ (∀ u, u < t → ¬ DoneAt mr mc X W u r c) ∧
    (∀ a, a < 16 → ymem ((run mr mc X W t).acc r c) a = some (AccelTask.yWord (X r c) (W r c) a)) ∧
    (run mr mc X W t).acc r c <+: (run mr mc X W (t + dy)).g.del r c ∧
    (∀ u, (run mr mc X W u).g.del r c <+: (run mr mc X W u).acc r c)

end RouterArray

/-! ## Part A. The grid of the closed array is the open grid under the stages' own traffic -/
namespace RouterArray

variable {σr σc : Type} {mr : Machine Interface.Inputs Interface.Outputs σr}
  {mc : Nat → Nat → Machine CoreInterface.Inputs CoreInterface.Outputs σc}

/-- The traffic of the closed run: what the 16 stages drive in cycle `t`. -/
def trafficAt (mr : Machine Interface.Inputs Interface.Outputs σr)
    (mc : Nat → Nat → Machine CoreInterface.Inputs CoreInterface.Outputs σc) (X W : Nat → Nat → AccelTask.Mat)
    (t : Nat) :
    Nat → Nat → RouterGrid.CoreOut := traffic (run mr mc X W t)

/-- The grid of the closed run is the grid of `RouterGrid.run` under the closed run's own traffic. -/
theorem run_g (mr : Machine Interface.Inputs Interface.Outputs σr)
    (mc : Nat → Nat → Machine CoreInterface.Inputs CoreInterface.Outputs σc) (X W : Nat → Nat → AccelTask.Mat) :
    ∀ t, (run mr mc X W t).g = RouterGrid.run mr (xmem X) (wmem W) (trafficAt mr mc X W) t
  | 0 => rfl
  | t + 1 => by
    show RouterGrid.step mr (xmem X) (wmem W) (run mr mc X W t).g (trafficAt mr mc X W t) = _
    rw [run_g mr mc X W t]; rfl

/-- What a router of the open grid drives under the closed run's traffic is what it drives in the closed run. -/
theorem outAt_run (mr : Machine Interface.Inputs Interface.Outputs σr)
    (mc : Nat → Nat → Machine CoreInterface.Inputs CoreInterface.Outputs σc) (X W : Nat → Nat → AccelTask.Mat)
    (t r c : Nat) :
    RouterGrid.outAt mr (xmem X) (wmem W) (trafficAt mr mc X W) t r c = routerOut mr (run mr mc X W t) r c := by
  show mr.out ((RouterGrid.run mr (xmem X) (wmem W) (trafficAt mr mc X W) t).s r c) (RouterGrid.routerIn
    (RouterGrid.run mr (xmem X) (wmem W) (trafficAt mr mc X W) t) (trafficAt mr mc X W t) r c) = _
  rw [← run_g]; rfl

/-- The grid after `t` cycles depends only on the traffic of the cycles before `t`. -/
theorem run_congr (m : Machine Interface.Inputs Interface.Outputs σr) (xm wm : RouterGrid.Mem)
    {env env' : Nat → Nat → Nat → RouterGrid.CoreOut} :
    ∀ t, (∀ u, u < t → env u = env' u) → RouterGrid.run m xm wm env t = RouterGrid.run m xm wm env' t
  | 0, _ => rfl
  | t + 1, h => by
    show RouterGrid.step m xm wm (RouterGrid.run m xm wm env t) (env t) =
      RouterGrid.step m xm wm (RouterGrid.run m xm wm env' t) (env' t)
    rw [run_congr m xm wm t (fun u hu => h u (Nat.lt_succ_of_lt hu)), h t (Nat.lt_succ_self t)]

/-- The Y port only ever adds to what it has stored for a tile. -/
theorem del_mono (mr : Machine Interface.Inputs Interface.Outputs σr)
    (mc : Nat → Nat → Machine CoreInterface.Inputs CoreInterface.Outputs σc) (X W : Nat → Nat → AccelTask.Mat)
    (r c : Nat) :
    ∀ k t, (run mr mc X W t).g.del r c <+: (run mr mc X W (t + k)).g.del r c
  | 0, _ => List.prefix_refl _
  | k + 1, t => List.IsPrefix.trans (del_mono mr mc X W r c k t) (List.prefix_append _ _)

end RouterArray

/-! ## Part B. One tile of the closed array is the single-core model, as long as the router answers correctly -/
namespace RouterArray

variable {σr σc : Type} {mr : Machine Interface.Inputs Interface.Outputs σr}
  {mc : Nat → Nat → Machine CoreInterface.Inputs CoreInterface.Outputs σc}

/-- The choice of the single-core model that stands for the stage of tile `(r, c)` in the world `w`: a response in the
    stage's register, or an offer with nothing outstanding (which `AccelTask.deliver` ignores); the write buffer empty;
    the data in the stage's registers. -/
def choiceOf (w : World σr σc) (r c : Nat) : AccelTask.Choice :=
  { da := decide (w.qa r c = [] ∨ (w.st r c).rda_valid = 1#1),
    dw := decide (w.qw r c = [] ∨ (w.st r c).rdw_valid = 1#1), rdy := decide ((w.st r c).full = 0#1),
    ga := (w.st r c).rda_data, gw := (w.st r c).rdw_data }

/-- The environment of the core of tile `(r, c)` in the closed run, as a sequence of choices. -/
def envOf (mr : Machine Interface.Inputs Interface.Outputs σr)
    (mc : Nat → Nat → Machine CoreInterface.Inputs CoreInterface.Outputs σc) (X W : Nat → Nat → AccelTask.Mat)
    (r c : Nat) :
    Nat → AccelTask.Choice := fun t => choiceOf (run mr mc X W t) r c

/-- Tile `(r, c)` of the closed array `w` and the single-core world `v` agree: the core's state, the reads outstanding
    at the core's ports, and the output memory, which is what the writes the stage accepted leave behind. -/
structure Sim (w : World σr σc) (r c : Nat) (v : AccelTask.World σc) : Prop where
  s : v.s = w.cs r c
  qa : v.qa = w.qa r c
  qw : v.qw = w.qw r c
  y : v.y = ymem (w.acc r c)

/-- One read channel of a tile, the core's ports against the router's ports. The reads outstanding at the core (`cq`)
    are: the one whose response is in the stage's register (the router has removed it from its own queue already, and
    the register holds its word), then the reads outstanding at the router (`gq`), then the request in the stage's
    register (the router has not seen it yet). -/
def ReadLink (word : Nat → BitVec 16) (cq gq : List Nat) (valid : BitVec 1) (data : BitVec 16) (req : BitVec 1)
    (addr : BitVec 4) : Prop :=
  ∃ pend, (valid = 1#1 → ∃ a, pend = [a] ∧ data = word a) ∧ (¬ valid = 1#1 → pend = []) ∧
    cq = pend ++ gq ++ (if req = 1#1 then [addr.toNat] else [])

/-- The bookkeeping at the core's ports and at the router's ports of tile `(r, c)` differ by what the stage holds: the
    two read channels as in `ReadLink`, and the stage has accepted the writes the router has accepted and the one in its
    buffer. -/
structure Link (X W : Nat → Nat → AccelTask.Mat) (w : World σr σc) (r c : Nat) : Prop where
  qa : ReadLink (xmem X r c) (w.qa r c) (w.g.qa r c) (w.st r c).rda_valid (w.st r c).rda_data (w.st r c).rda_req
    (w.st r c).rda_addr
  qw : ReadLink (wmem W r c) (w.qw r c) (w.g.qw r c) (w.st r c).rdw_valid (w.st r c).rdw_data (w.st r c).rdw_req
    (w.st r c).rdw_addr
  acc : w.acc r c = w.g.acc r c ++ (if (w.st r c).full = 1#1 then [((w.st r c).wr_addr.toNat, (w.st r c).wr_data)]
    else [])

/-- The router's read responses to tile `(r, c)` in this cycle are right: each answers the oldest read outstanding at
    the router with that word of the tile's memory (`rda_safe` and `rdw_safe` of `RouterGrid.TileOK`, for one cycle). -/
def ReadsOK (mr : Machine Interface.Inputs Interface.Outputs σr) (X W : Nat → Nat → AccelTask.Mat)
    (w : World σr σc) (r c : Nat) : Prop :=
  ((routerOut mr w r c).c_rda_valid = 1#1 →
    ∃ a rest, w.g.qa r c = a :: rest ∧ (routerOut mr w r c).c_rda_data = xmem X r c a) ∧
  ((routerOut mr w r c).c_rdw_valid = 1#1 →
    ∃ a rest, w.g.qw r c = a :: rest ∧ (routerOut mr w r c).c_rdw_data = wmem W r c a)

section
variable {word : Nat → BitVec 16} {cq gq : List Nat} {v : BitVec 1} {x : BitVec 16} {req : BitVec 1} {addr : BitVec 4}

/-- A response the core sees answers its oldest outstanding read, with the right word. -/
theorem ReadLink.sees (h : ReadLink word cq gq v x req addr) (hv : v = 1#1) :
    ∃ a rest, cq = a :: rest ∧ x = word a := by
  obtain ⟨pend, h1, -, e⟩ := h
  obtain ⟨a, rfl, ex⟩ := h1 hv
  exact ⟨a, gq ++ (if req = 1#1 then [addr.toNat] else []), by rw [e]; rfl, ex⟩

/-- After a clock edge the router has no more reads outstanding than the core had before it. -/
theorem ReadLink.length_le (h : ReadLink word cq gq v x req addr) (p : Prop) [Decidable p] :
    ((if p then gq.tail else gq) ++ (if req = 1#1 then [addr.toNat] else [])).length ≤ cq.length := by
  obtain ⟨pend, -, -, e⟩ := h
  rw [e, List.length_append, List.length_append, List.length_append]
  by_cases hp : p
  · rw [if_pos hp, List.length_tail]; omega
  · rw [if_neg hp]; omega

/-- A clock edge keeps the link of a read channel when the router's response of the cycle is right: the response in the
    register leaves the core's queue, the request in the register joins the router's queue, and the registers take the
    router's response (`v'`, `x'`) and the core's request (`req'`, `addr'`). -/
theorem ReadLink.step (h : ReadLink word cq gq v x req addr) {v' : BitVec 1} {x' : BitVec 16} (req' : BitVec 1)
    (addr' : BitVec 4) (ok : v' = 1#1 → ∃ a rest, gq = a :: rest ∧ x' = word a) :
    ReadLink word ((if v = 1#1 then cq.tail else cq) ++ (if req' = 1#1 then [addr'.toNat] else []))
      ((if v' = 1#1 then gq.tail else gq) ++ (if req = 1#1 then [addr.toNat] else [])) v' x' req' addr' := by
  obtain ⟨pend, h1, h0, e⟩ := h
  have core : (if v = 1#1 then cq.tail else cq) = gq ++ (if req = 1#1 then [addr.toNat] else []) := by
    by_cases hv : v = 1#1
    · obtain ⟨a, rfl, -⟩ := h1 hv
      rw [if_pos hv, e]; rfl
    · rw [if_neg hv, e, h0 hv]; rfl
  rw [core]
  by_cases hv' : v' = 1#1
  · obtain ⟨a, rest, eq, ex⟩ := ok hv'
    refine ⟨[a], fun _ => ⟨a, rfl, ex⟩, fun n => absurd hv' n, ?_⟩
    rw [if_pos hv', eq]; rfl
  · refine ⟨[], fun y => absurd y hv', fun _ => rfl, ?_⟩
    rw [if_neg hv']; rfl

/-- If the router has nothing outstanding after a clock edge, then before it the core saw a response or had nothing
    outstanding, or the router gave a response (`p`), which the core sees after the edge. -/
theorem ReadLink.live (h : ReadLink word cq gq v x req addr) {p : Prop} [Decidable p]
    (e : (if p then gq.tail else gq) ++ (if req = 1#1 then [addr.toNat] else []) = []) : (cq = [] ∨ v = 1#1) ∨ p := by
  obtain ⟨pend, -, h0, eq⟩ := h
  by_cases hv : v = 1#1
  · exact Or.inl (Or.inr hv)
  · by_cases hp : p
    · exact Or.inr hp
    · rw [if_neg hp] at e
      rw [List.append_assoc, e, h0 hv] at eq
      exact Or.inl (Or.inl eq)

end

theorem ofBool_decide (v : BitVec 1) : BitVec.ofBool (decide (v = 1#1)) = v := by
  rcases BitVec.eq_zero_or_eq_one v with h | h <;> subst h <;> rfl

theorem ofBool_decide_zero (v : BitVec 1) : BitVec.ofBool (decide (v = 0#1)) = if v = 0#1 then 1#1 else 0#1 := by
  rcases BitVec.eq_zero_or_eq_one v with h | h <;> subst h <;> rfl

/-- An offer with nothing outstanding is no delivery: the model delivers exactly when the core sees a response. -/
theorem deliver_eq {q : List Nat} {v : BitVec 1} (h : v = 1#1 → q ≠ []) :
    AccelTask.deliver (decide (q = [] ∨ v = 1#1)) q = decide (v = 1#1) := by
  unfold AccelTask.deliver
  by_cases hv : v = 1#1
  · have := h hv
    cases q <;> simp_all
  · cases q <;> simp [hv]

/-- The data of a read channel of the model: the word of the oldest request when the core sees a (right) response, else
    whatever the register holds. -/
theorem data_eq {q : List Nat} {v : BitVec 1} {x : BitVec 16} {word : Nat → BitVec 16}
    (h : v = 1#1 → ∃ a rest, q = a :: rest ∧ x = word a) :
    (if AccelTask.deliver (decide (q = [] ∨ v = 1#1)) q = true then word (q.headD 0) else x) = x := by
  rw [deliver_eq (fun hv => by obtain ⟨a, rest, e, -⟩ := h hv; rw [e]; exact List.cons_ne_nil a rest)]
  by_cases hv : v = 1#1
  · obtain ⟨a, rest, e, ex⟩ := h hv
    rw [if_pos (decide_eq_true hv), e, ex]; rfl
  · rw [if_neg (by simpa using hv)]

theorem inputs_ext {i j : CoreInterface.Inputs} (h1 : i.rda_valid = j.rda_valid) (h2 : i.rda_data = j.rda_data)
    (h3 : i.rdw_valid = j.rdw_valid) (h4 : i.rdw_data = j.rdw_data) (h5 : i.wr_ready = j.wr_ready) : i = j := by
  cases i; cases j; simp_all

/-- A response the core sees has a request to answer. -/
theorem Link.ne_nil {X W : Nat → Nat → AccelTask.Mat} {w : World σr σc} {r c : Nat} (hl : Link X W w r c) :
    ((w.st r c).rda_valid = 1#1 → w.qa r c ≠ []) ∧ ((w.st r c).rdw_valid = 1#1 → w.qw r c ≠ []) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, rest, e, -⟩ := hl.qa.sees h; rw [e]; exact List.cons_ne_nil a rest
  · obtain ⟨a, rest, e, -⟩ := hl.qw.sees h; rw [e]; exact List.cons_ne_nil a rest

/-- The single-core model computes the inputs that the stage shows the core. -/
theorem inputs_eq {X W : Nat → Nat → AccelTask.Mat} {w : World σr σc} {r c : Nat} {v : AccelTask.World σc}
    (hs : Sim w r c v) (hl : Link X W w r c) : AccelTask.inputs (X r c) (W r c) v (choiceOf w r c) = coreIn w r c := by
  apply inputs_ext
  · show BitVec.ofBool (AccelTask.deliver (choiceOf w r c).da v.qa) = _
    rw [hs.qa]; show BitVec.ofBool (AccelTask.deliver (decide _) _) = _
    rw [deliver_eq hl.ne_nil.1, ofBool_decide]; rfl
  · show (if AccelTask.deliver (choiceOf w r c).da v.qa = true then AccelTask.xWord (X r c) (v.qa.headD 0)
      else (w.st r c).rda_data) = _
    rw [hs.qa]; exact data_eq (word := AccelTask.xWord (X r c)) hl.qa.sees
  · show BitVec.ofBool (AccelTask.deliver (choiceOf w r c).dw v.qw) = _
    rw [hs.qw]; show BitVec.ofBool (AccelTask.deliver (decide _) _) = _
    rw [deliver_eq hl.ne_nil.2, ofBool_decide]; rfl
  · show (if AccelTask.deliver (choiceOf w r c).dw v.qw = true then AccelTask.wWord (W r c) (v.qw.headD 0)
      else (w.st r c).rdw_data) = _
    rw [hs.qw]; exact data_eq (word := AccelTask.wWord (W r c)) hl.qw.sees
  · exact ofBool_decide_zero _

/-- No write, no word. -/
theorem ymem_nil (a : Nat) : ymem [] a = none := rfl

/-- One more write: the word at its address is replaced. -/
theorem ymem_append (l : List (Nat × BitVec 44)) (p : Nat × BitVec 44) (a : Nat) :
    ymem (l ++ [p]) a = if a = p.1 then some p.2 else ymem l a := by
  simp only [ymem, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The simulation is kept by a clock edge in which the responses the core sees are right. -/
theorem sim_step {X W : Nat → Nat → AccelTask.Mat} {w : World σr σc} {r c : Nat} {v : AccelTask.World σc}
    (hs : Sim w r c v) (hl : Link X W w r c) :
    Sim (step mr mc (xmem X) (wmem W) w) r c (AccelTask.step (mc r c) (X r c) (W r c) v (choiceOf w r c)) := by
  have hi := inputs_eq hs hl
  have da : AccelTask.deliver (choiceOf w r c).da (w.qa r c) = decide ((w.st r c).rda_valid = 1#1) :=
    deliver_eq hl.ne_nil.1
  have dw : AccelTask.deliver (choiceOf w r c).dw (w.qw r c) = decide ((w.st r c).rdw_valid = 1#1) :=
    deliver_eq hl.ne_nil.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (mc r c).next v.s (AccelTask.inputs (X r c) (W r c) v (choiceOf w r c)) =
      (mc r c).next (w.cs r c) (coreIn w r c)
    rw [hi, hs.s]
  · simp only [AccelTask.step, step, hi, hs.s, hs.qa, da, decide_eq_true_eq]
    rfl
  · simp only [AccelTask.step, step, hi, hs.s, hs.qw, dw, decide_eq_true_eq]
    rfl
  · funext a
    simp only [AccelTask.step, step, hi, hs.s, hs.y]
    show _ = ymem (w.acc r c ++ if (coreOut mc w r c).wr_valid = 1#1 ∧ (w.st r c).full = 0#1 then
      [((coreOut mc w r c).wr_addr.toNat, (coreOut mc w r c).wr_data)] else []) a
    by_cases h : (coreOut mc w r c).wr_valid = 1#1 ∧ (w.st r c).full = 0#1
    · rw [if_pos h, ymem_append]
      by_cases e : a = (coreOut mc w r c).wr_addr.toNat
      · rw [if_pos e, if_pos ⟨h.1, decide_eq_true h.2, e⟩]; rfl
      · rw [if_neg e, if_neg (fun x => e x.2.2)]
    · rw [if_neg h, List.append_nil, if_neg (fun x => h ⟨x.1, of_decide_eq_true x.2.1⟩)]

/-- At reset nothing is outstanding and the stage is empty. -/
theorem link_init (mr : Machine Interface.Inputs Interface.Outputs σr)
    (mc : Nat → Nat → Machine CoreInterface.Inputs CoreInterface.Outputs σc) (X W : Nat → Nat → AccelTask.Mat)
    (r c : Nat) :
    Link X W (run mr mc X W 0) r c := by
  have z : ¬ ((0#1 : BitVec 1) = 1#1) := by decide
  exact ⟨⟨[], fun h => absurd h z, fun _ => rfl, rfl⟩, ⟨[], fun h => absurd h z, fun _ => rfl, rfl⟩, rfl⟩

/-- The link is kept by a clock edge in which the router's read responses are right. -/
theorem link_step {X W : Nat → Nat → AccelTask.Mat} {w : World σr σc} {r c : Nat} (hl : Link X W w r c)
    (hk : ReadsOK mr X W w r c) : Link X W (step mr mc (xmem X) (wmem W) w) r c := by
  refine ⟨hl.qa.step _ _ hk.1, hl.qw.step _ _ hk.2, ?_⟩
  show w.acc r c ++ (if (coreOut mc w r c).wr_valid = 1#1 ∧ (w.st r c).full = 0#1 then
      [((coreOut mc w r c).wr_addr.toNat, (coreOut mc w r c).wr_data)] else []) =
    w.g.acc r c ++ (if (w.st r c).full = 1#1 ∧ (routerOut mr w r c).c_wr_ready = 1#1 then
      [((w.st r c).wr_addr.toNat, (w.st r c).wr_data)] else []) ++
    (if ((w.st r c).next (coreOut mc w r c) (routerOut mr w r c)).full = 1#1 then
      [(((w.st r c).next (coreOut mc w r c) (routerOut mr w r c)).wr_addr.toNat,
        ((w.st r c).next (coreOut mc w r c) (routerOut mr w r c)).wr_data)] else [])
  rw [hl.acc]
  rcases BitVec.eq_zero_or_eq_one (w.st r c).full with f | f
  · by_cases e : (coreOut mc w r c).wr_valid = 1#1 <;> simp [Stage.next, f, e]
  · by_cases e : (routerOut mr w r c).c_wr_ready = 1#1 <;> simp [Stage.next, f, e]

end RouterArray

/-! ## Part C. Breaking the circle: the router's guarantee in cycle `T` needs C1 only for the traffic up to cycle `T` -/
namespace RouterArray

variable {σr σc : Type} {mr : Machine Interface.Inputs Interface.Outputs σr}
  {mc : Nat → Nat → Machine CoreInterface.Inputs CoreInterface.Outputs σc}

/-- The traffic `env` in the cycles before `T`, and silent stages from cycle `T` on. -/
def cut (T : Nat) (env : Nat → Nat → Nat → RouterGrid.CoreOut) : Nat → Nat → Nat → RouterGrid.CoreOut :=
  fun u => if u < T then env u else fun _ _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- Up to cycle `T` the grid does not see the cut. -/
theorem run_cut (m : Machine Interface.Inputs Interface.Outputs σr) (xm wm : RouterGrid.Mem)
    (env : Nat → Nat → Nat → RouterGrid.CoreOut) {T t : Nat} (h : t ≤ T) :
    RouterGrid.run m xm wm (cut T env) t = RouterGrid.run m xm wm env t :=
  run_congr m xm wm t (fun _ hu => if_pos (Nat.lt_of_lt_of_le hu h))

/-- Before cycle `T` the routers drive what they drive without the cut. -/
theorem outAt_cut (m : Machine Interface.Inputs Interface.Outputs σr) (xm wm : RouterGrid.Mem)
    (env : Nat → Nat → Nat → RouterGrid.CoreOut) {T t : Nat} (h : t < T) (r c : Nat) :
    RouterGrid.outAt m xm wm (cut T env) t r c = RouterGrid.outAt m xm wm env t r c := by
  have e : cut T env t = env t := if_pos h
  simp only [RouterGrid.outAt, run_cut m xm wm env (Nat.le_of_lt h), e]

/-- A queue does not grow in a cycle without a request. -/
theorem length_noreq (q l : List Nat) (p : Prop) [Decidable p] :
    ((if p then q.tail else q) ++ (if (0#1 : BitVec 1) = 1#1 then l else [])).length ≤ q.length := by
  have z : ¬ ((0#1 : BitVec 1) = 1#1) := by decide
  rw [if_neg z, List.append_nil]
  by_cases hp : p
  · rw [if_pos hp, List.length_tail]; exact Nat.sub_le _ _
  · rw [if_neg hp]; exact Nat.le_refl _

/-- A traffic that keeps C1 up to cycle `T` and is cut off there keeps C1 in all cycles. -/
theorem cut_keepsC1 (m : Machine Interface.Inputs Interface.Outputs σr) (xm wm : RouterGrid.Mem)
    (env : Nat → Nat → Nat → RouterGrid.CoreOut) (T : Nat)
    (h : ∀ t, t ≤ T → ∀ r c, r < 4 → c < 4 → ((RouterGrid.run m xm wm env t).qa r c).length ≤ 2 ∧
      ((RouterGrid.run m xm wm env t).qw r c).length ≤ 2) : RouterGrid.KeepsC1 m xm wm (cut T env) := by
  have after : ∀ k r c, r < 4 → c < 4 → ((RouterGrid.run m xm wm (cut T env) (T + k)).qa r c).length ≤ 2 ∧
      ((RouterGrid.run m xm wm (cut T env) (T + k)).qw r c).length ≤ 2 := by
    intro k
    induction k with
    | zero =>
      intro r c hr hc
      rw [Nat.add_zero, run_cut m xm wm env (Nat.le_refl T)]; exact h T (Nat.le_refl T) r c hr hc
    | succ k ih =>
      intro r c hr hc
      have e : cut T env (T + k) = fun _ _ => ⟨0, 0, 0, 0, 0, 0, 0⟩ := if_neg (by omega)
      show ((RouterGrid.step m xm wm (RouterGrid.run m xm wm (cut T env) (T + k)) (cut T env (T + k))).qa r c).length
        ≤ 2 ∧ ((RouterGrid.step m xm wm (RouterGrid.run m xm wm (cut T env) (T + k)) (cut T env (T + k))).qw r c).length
        ≤ 2
      rw [e]
      exact ⟨Nat.le_trans (length_noreq _ _ _) (ih r c hr hc).1, Nat.le_trans (length_noreq _ _ _) (ih r c hr hc).2⟩
  intro t r c hr hc
  by_cases ht : t ≤ T
  · rw [run_cut m xm wm env ht]; exact h t ht r c hr hc
  · have e : t = T + (t - T) := by omega
    rw [e]; exact after (t - T) r c hr hc

/-- If the grid of the closed run keeps C1 up to cycle `T + 1`, the router's read responses in cycle `T` are right: the
    traffic is cut off after cycle `T`, the last cycle a router's outputs of cycle `T` can depend on. -/
theorem readsOK_of_bound {d_p dy : Nat} (hr : RouterGrid.Contract d_p dy mr) (X W : Nat → Nat → AccelTask.Mat) (T : Nat)
    (h : ∀ t, t ≤ T + 1 → ∀ r c, r < 4 → c < 4 → ((run mr mc X W t).g.qa r c).length ≤ 2 ∧
      ((run mr mc X W t).g.qw r c).length ≤ 2) :
    ∀ r c, r < 4 → c < 4 → ReadsOK mr X W (run mr mc X W T) r c := by
  intro r c hr' hc
  have hk : RouterGrid.KeepsC1 mr (xmem X) (wmem W) (cut (T + 1) (trafficAt mr mc X W)) :=
    cut_keepsC1 mr (xmem X) (wmem W) (trafficAt mr mc X W) (T + 1) (fun t ht => by rw [← run_g]; exact h t ht)
  have ok := hr (xmem X) (wmem W) (cut (T + 1) (trafficAt mr mc X W)) hk r c hr' hc
  have e : RouterGrid.run mr (xmem X) (wmem W) (cut (T + 1) (trafficAt mr mc X W)) T = (run mr mc X W T).g := by
    rw [run_cut mr (xmem X) (wmem W) (trafficAt mr mc X W) (Nat.le_succ T), run_g]
  have a := ok.rda_safe T
  have b := ok.rdw_safe T
  rw [outAt_cut mr (xmem X) (wmem W) (trafficAt mr mc X W) (Nat.lt_succ_self T), outAt_run, e] at a b
  exact ⟨a, b⟩

/-- C1 at the routers' ports from C1 of the cores: after a clock edge a router has no more reads outstanding than its
    core had before the edge, and a core that is the single-core model has at most two. -/
theorem grid_bound (h1 : ∀ r c, AccelCredit.CreditLimit 2 (mc r c)) (X W : Nat → Nat → AccelTask.Mat) (T : Nat)
    (hs : ∀ t, t ≤ T → ∀ r c, r < 4 → c < 4 →
      Sim (run mr mc X W t) r c (AccelTask.run (mc r c) (X r c) (W r c) (envOf mr mc X W r c) t) ∧
      Link X W (run mr mc X W t) r c) :
    ∀ t, t ≤ T + 1 → ∀ r c, r < 4 → c < 4 → ((run mr mc X W t).g.qa r c).length ≤ 2 ∧
      ((run mr mc X W t).g.qw r c).length ≤ 2
  | 0, _, _, _, _, _ => ⟨Nat.zero_le 2, Nat.zero_le 2⟩
  | t + 1, ht, r, c, hr, hc => by
    obtain ⟨s, l⟩ := hs t (by omega) r c hr hc
    have b := h1 r c (X r c) (W r c) (envOf mr mc X W r c) t
    rw [s.qa, s.qw] at b
    exact ⟨Nat.le_trans (l.qa.length_le _) b.1, Nat.le_trans (l.qw.length_le _) b.2⟩

/-- The closed run up to cycle `T`, tile by tile, is the single-core model under the environment `envOf`, and the two
    sides of every stage are linked: both up to `T` give C1 at the routers up to `T + 1` (by C1 of the core), so right
    responses of the routers in cycle `T`, so one more step. -/
theorem sim_upto {d_p dy : Nat} (hr : RouterGrid.Contract d_p dy mr) (h1 : ∀ r c, AccelCredit.CreditLimit 2 (mc r c))
    (X W : Nat → Nat → AccelTask.Mat) : ∀ T t, t ≤ T → ∀ r c, r < 4 → c < 4 →
      Sim (run mr mc X W t) r c (AccelTask.run (mc r c) (X r c) (W r c) (envOf mr mc X W r c) t) ∧
      Link X W (run mr mc X W t) r c
  | 0, t, ht, r, c, _, _ => by
    have e : t = 0 := by omega
    subst e; exact ⟨⟨rfl, rfl, rfl, rfl⟩, link_init mr mc X W r c⟩
  | T + 1, t, ht, r, c, hr', hc => by
    by_cases h : t ≤ T
    · exact sim_upto hr h1 X W T t h r c hr' hc
    · have e : t = T + 1 := by omega
      subst e
      have bound := grid_bound h1 X W T (fun t ht r c hr' hc => sim_upto hr h1 X W T t ht r c hr' hc)
      obtain ⟨s, l⟩ := sim_upto hr h1 X W T T (Nat.le_refl T) r c hr' hc
      exact ⟨sim_step s l, link_step l (readsOK_of_bound hr X W T bound r c hr' hc)⟩

end RouterArray

/-! ## Part D. The composition -/
namespace RouterArray

variable {σr σc : Type} {mr : Machine Interface.Inputs Interface.Outputs σr}
  {mc : Nat → Nat → Machine CoreInterface.Inputs CoreInterface.Outputs σc}

/-- A cycle with a full buffer and the router's `c_wr_ready`: the buffer is empty after the clock edge, and the router
    has then accepted all the writes the stage had accepted. -/
theorem buffer_ready {X W : Nat → Nat → AccelTask.Mat} {w : World σr σc} {r c : Nat} (hl : Link X W w r c)
    (f : (w.st r c).full = 1#1) (e : (routerOut mr w r c).c_wr_ready = 1#1) :
    ((step mr mc (xmem X) (wmem W) w).st r c).full = 0#1 ∧ w.acc r c = (step mr mc (xmem X) (wmem W) w).g.acc r c := by
  constructor
  · show (if (w.st r c).full = 1#1 then (if (routerOut mr w r c).c_wr_ready = 1#1 then 0#1 else 1#1) else _) = 0#1
    rw [if_pos f, if_pos e]
  · show _ = w.g.acc r c ++ (if (w.st r c).full = 1#1 ∧ (routerOut mr w r c).c_wr_ready = 1#1 then
      [((w.st r c).wr_addr.toNat, (w.st r c).wr_data)] else [])
    rw [hl.acc, if_pos f, if_pos ⟨f, e⟩]

/-- A cycle with a full buffer and without the router's `c_wr_ready`: the buffer stays full, and the stage accepts
    nothing from the core. -/
theorem buffer_wait (xm wm : RouterGrid.Mem) {w : World σr σc} {r c : Nat} (f : (w.st r c).full = 1#1)
    (e : ¬ (routerOut mr w r c).c_wr_ready = 1#1) :
    ((step mr mc xm wm w).st r c).full = 1#1 ∧ (step mr mc xm wm w).acc r c = w.acc r c := by
  constructor
  · show (if (w.st r c).full = 1#1 then (if (routerOut mr w r c).c_wr_ready = 1#1 then 0#1 else 1#1) else _) = 1#1
    rw [if_pos f, if_neg e]
  · show w.acc r c ++ (if (coreOut mc w r c).wr_valid = 1#1 ∧ (w.st r c).full = 0#1 then _ else []) = _
    rw [if_neg (fun x => absurd (f.symm.trans x.2) (by decide)), List.append_nil]

/-- A write in the buffer in cycle `t` and the router's `c_wr_ready` in cycle `t + k`: after one of the cycles from `t`
    to `t + k` the router has accepted exactly the writes the stage had accepted by cycle `t`. -/
theorem buffer_accepted (X W : Nat → Nat → AccelTask.Mat) (r c : Nat) (hl : ∀ t, Link X W (run mr mc X W t) r c) :
    ∀ k t, ((run mr mc X W t).st r c).full = 1#1 → (routerOut mr (run mr mc X W (t + k)) r c).c_wr_ready = 1#1 →
      ∃ u, u ≤ t + k ∧ (run mr mc X W t).acc r c = (run mr mc X W (u + 1)).g.acc r c
  | 0, t, f, e => ⟨t, Nat.le_refl t, (buffer_ready (hl t) f e).2⟩
  | k + 1, t, f, e => by
    by_cases e0 : (routerOut mr (run mr mc X W t) r c).c_wr_ready = 1#1
    · exact ⟨t, by omega, (buffer_ready (hl t) f e0).2⟩
    · obtain ⟨f', a⟩ := buffer_wait (mc := mc) (xmem X) (wmem W) f e0
      rw [show t + (k + 1) = t + 1 + k by omega] at e
      obtain ⟨u, hu, eq⟩ := buffer_accepted X W r c hl k (t + 1) f' e
      exact ⟨u, by omega, a.symm.trans eq⟩

/-- The composition with the two windows of the router apart: `d_p` for the reads and `c_wr_ready`, `dy` for the storing
    of an accepted write. A tile sees `d_p` plus 2: a request reaches the router one cycle after the tile drives it, and
    a response reaches the tile one cycle after the router drives it. A write the stage has accepted is accepted by the
    router within `d_p` cycles and stored within `dy` more. -/
theorem done_within_windows {d_p dy : Nat} {T : Nat → Nat → Nat} (hr : RouterGrid.Contract d_p dy mr)
    (h1 : ∀ r c, AccelCredit.CreditLimit 2 (mc r c)) (h2 : ∀ r c, Supervisor.DoneBy (T r c) (d_p + 2) (mc r c)) :
    DoneWithin T (d_p + dy) mr mc := by
  intro X W r c hr' hc
  have sim : ∀ t r c, r < 4 → c < 4 →
      Sim (run mr mc X W t) r c (AccelTask.run (mc r c) (X r c) (W r c) (envOf mr mc X W r c) t) ∧
      Link X W (run mr mc X W t) r c := fun t => sim_upto hr h1 X W t t (Nat.le_refl t)
  have keeps : RouterGrid.KeepsC1 mr (xmem X) (wmem W) (trafficAt mr mc X W) := fun t => by
    rw [← run_g]; exact grid_bound h1 X W t (fun u _ => sim u) t (Nat.le_succ t)
  have ok := hr (xmem X) (wmem W) (trafficAt mr mc X W) keeps r c hr' hc
  have link : ∀ t, Link X W (run mr mc X W t) r c := fun t => (sim t r c hr' hc).2
  have done_iff : ∀ t, AccelTask.DoneAt (mc r c) (X r c) (W r c) (envOf mr mc X W r c) t ↔ DoneAt mr mc X W t r c := by
    intro t
    show ((mc r c).out (AccelTask.run (mc r c) (X r c) (W r c) (envOf mr mc X W r c) t).s (AccelTask.inputs (X r c)
      (W r c) (AccelTask.run (mc r c) (X r c) (W r c) (envOf mr mc X W r c) t)
      (choiceOf (run mr mc X W t) r c))).done = 1#1 ↔
      ((mc r c).out ((run mr mc X W t).cs r c) (coreIn (run mr mc X W t) r c)).done = 1#1
    rw [inputs_eq (sim t r c hr' hc).1 (link t), (sim t r c hr' hc).1.s]
  have fair : AccelBounded.BoundedFair (d_p + 2) (envOf mr mc X W r c) := by
    intro t
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨u, a, b, e⟩ := ok.rda_live (t + 1)
      rw [outAt_run, ← run_g] at e
      rcases e with e | e
      · obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
        rcases (link u).qa.live e with s | s
        · exact ⟨u, by omega, by omega, decide_eq_true s⟩
        · exact ⟨u + 1, by omega, by omega, decide_eq_true (Or.inr s)⟩
      · exact ⟨u + 1, by omega, by omega, decide_eq_true (Or.inr e)⟩
    · obtain ⟨u, a, b, e⟩ := ok.rdw_live (t + 1)
      rw [outAt_run, ← run_g] at e
      rcases e with e | e
      · obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
        rcases (link u).qw.live e with s | s
        · exact ⟨u, by omega, by omega, decide_eq_true s⟩
        · exact ⟨u + 1, by omega, by omega, decide_eq_true (Or.inr s)⟩
      · exact ⟨u + 1, by omega, by omega, decide_eq_true (Or.inr e)⟩
    · obtain ⟨u, a, b, e⟩ := ok.wr_live t
      rw [outAt_run] at e
      rcases BitVec.eq_zero_or_eq_one ((run mr mc X W u).st r c).full with f | f
      · exact ⟨u, a, by omega, decide_eq_true f⟩
      · exact ⟨u + 1, by omega, by omega, decide_eq_true (buffer_ready (mc := mc) (link u) f e).1⟩
  obtain ⟨t, ht, dt, first, y⟩ := h2 r c (X r c) (W r c) (envOf mr mc X W r c) fair
  refine ⟨t, ht, (done_iff t).mp dt, fun u hu du => first u hu ((done_iff u).mpr du), fun a ha => ?_, ?_, ?_⟩
  · rw [← (sim t r c hr' hc).1.y]; exact y a ha
  · have stored : ∀ u, (run mr mc X W u).g.acc r c <+: (run mr mc X W (u + dy)).g.del r c := fun u => by
      have e := ok.wr_done u
      rw [← run_g, ← run_g] at e; exact e
    rcases BitVec.eq_zero_or_eq_one ((run mr mc X W t).st r c).full with f | f
    · have e : (run mr mc X W t).acc r c = (run mr mc X W t).g.acc r c := by
        rw [(link t).acc, if_neg (by rw [f]; decide), List.append_nil]
      rw [e, show t + (d_p + dy) = t + dy + d_p by omega]
      exact List.IsPrefix.trans (stored t) (del_mono mr mc X W r c d_p (t + dy))
    · obtain ⟨u, a, b, e⟩ := ok.wr_live t
      rw [outAt_run] at e
      obtain ⟨k, rfl⟩ : ∃ k, u = t + k := ⟨u - t, by omega⟩
      obtain ⟨u', hu', eq⟩ := buffer_accepted X W r c link k t f e
      rw [eq, show t + (d_p + dy) = u' + 1 + dy + (t + d_p - (u' + 1)) by omega]
      exact List.IsPrefix.trans (stored (u' + 1)) (del_mono mr mc X W r c _ _)
  · intro u
    have e := ok.wr_safe u
    rw [← run_g] at e
    rw [(link u).acc]
    exact List.IsPrefix.trans e (List.prefix_append _ _)

/-- **The composition theorem of the array.** A router that keeps its contract with a window `d_p` at its own ports,
    and tile machines that each keep C1 (at most two outstanding requests per read channel) and are done within
    `T r c` cycles when served within `d_p + 2`: in the closed array, with the register stage between every tile machine
    and its router, tile `(r, c)` is done within `T r c` cycles, with `X · W` accepted by its stage then and stored
    `2 * d_p` cycles later. -/
theorem done_within {σr σc : Type} {d_p : Nat} {T : Nat → Nat → Nat}
    {mr : Machine Interface.Inputs Interface.Outputs σr}
    {mc : Nat → Nat → Machine CoreInterface.Inputs CoreInterface.Outputs σc} (hr : RouterGrid.Contract d_p d_p mr)
    (h1 : ∀ r c, AccelCredit.CreditLimit 2 (mc r c)) (h2 : ∀ r c, Supervisor.DoneBy (T r c) (d_p + 2) (mc r c)) :
    DoneWithin T (2 * d_p) mr mc := by
  rw [Nat.two_mul]; exact done_within_windows hr h1 h2

end RouterArray

/-! ## Part E. The array of cores behind supervisors, with upsets -/
namespace RouterArray

variable {σr σ : Type} {mr : Machine Interface.Inputs Interface.Outputs σr}

/-- The window of a router contract is at least one cycle: under silent stages, which keep C1, `c_wr_ready` is high in
    one of the next `d_p` cycles. -/
theorem window_pos {d_p dy : Nat} (hr : RouterGrid.Contract d_p dy mr) : 0 < d_p := by
  have hk : RouterGrid.KeepsC1 mr (fun _ _ _ => 0) (fun _ _ _ => 0) (cut 0 (fun _ _ _ => ⟨0, 0, 0, 0, 0, 0, 0⟩)) :=
    cut_keepsC1 mr _ _ _ 0 (fun t ht r c _ _ => by
      have e : t = 0 := by omega
      subst e; exact ⟨Nat.zero_le 2, Nat.zero_le 2⟩)
  obtain ⟨u, a, b, _⟩ := (hr _ _ _ hk 0 0 (by decide) (by decide)).wr_live 0
  omega

/-- **The array with upsets.** A router that keeps its contract with a window `d_p ≤ 18` at its own ports, and in
    every tile a core with the contract C3 (bound `B`) behind a supervisor, where the core of tile `(r, c)` has no
    upset or one, `up r c` (the cycle and the register bit): a tile without an upset is done within `B` cycles, a tile
    with one within `2 * B + 2 * (d_p + 2) + 2`, each with `X · W` accepted by its stage at its first `done` cycle and
    stored `d_p + dy` cycles later. -/
theorem upset_array {m : Machine CoreInterface.Inputs CoreInterface.Outputs σ} {flipBit : σ → Nat → σ}
    {B n d_p dy : Nat}
    (hr : RouterGrid.Contract d_p dy mr) (hd : d_p ≤ 18) (hc : AccelUpset.Contract B m n flipBit)
    (up : Nat → Nat → Option (Nat × Nat)) (hup : ∀ r c tf k, up r c = some (tf, k) → k < n) :
    DoneWithin (fun r c => Supervisor.bound B (d_p + 2) (up r c)) (d_p + dy) mr
      (fun r c => Supervisor.machine m flipBit (up r c)) :=
  done_within_windows hr (fun r c => Supervisor.credit hc (hup r c))
    (fun r c => Supervisor.done_by hc (by omega) (hup r c))

end RouterArray
