import SpireSemantics
import Interface

open SpireSemantics Interface

/-! # Contract C6 of the router slot `noc_router`: one router cell of the 4 x 4 array

Sixteen tiles, each one core (`accel_core`) and one router. The X memory is on the west side with one port per row,
the W memory on the north side with one port per column, the Y memory on the east side with one port per row. Traffic
runs on straight lines: a core's X reads travel west along its row and the responses come back east, its W reads
travel north along its column and the responses come back south, its Y writes travel east along its row.

The grid is fixed and belongs to the slot, the router cell is the design. The grid owns one register on every link,
also on the link between the last router and a memory port, so a flit moves one hop per cycle and no combinational
path crosses a tile boundary. A flit carries a hop tag. A memory port answers a read one cycle after it sees the
request, with the request's tag, and reads the word of the tile whose distance from the port equals the tag; the Y
port stores a write into the memory of the tile at that distance. A cell that sends its own flit with tag 0, adds 1
to every request or write it forwards and subtracts 1 from every response it forwards meets this convention.

The statement is for every sequence of core outputs (`env`), not for one core: the rely is only that the cores keep
C1, at most two outstanding requests per read channel (`KeepsC1`). The guarantee per tile (`TileOK d_p dy`) is what a
core's contracts rely on: the tile's reads are answered in order with the right word, at least one response in every
`d_p` cycles while a request is outstanding, `wr_ready` high at least once in every `d_p` cycles, and every accepted
write stored in order in the tile's Y memory within `dy` cycles.

In the array a register stage of the harness sits between a core and its router (testbench `tb.sv`, module
`core_stage`; the array theorem models it): what the router drives toward the core goes into registers and what the
core drives comes out of registers. The contract is stated at the router's own ports, so the stage is not in this
model, and `env` is what the stages drive. `d_p` is the window at these ports. The slot's `Spec.Correct d_r` counts the
window `d_r` where the core sees it, behind the stage, and asks for this contract with `d_p = d_r - 2`. -/
namespace RouterGrid

/-- A flit on a link: valid bit, hop tag, payload. -/
structure Flit (α : Type) where
  valid : BitVec 1
  hop : BitVec 2
  pay : α

/-- What the core side drives toward a router in one cycle: the outputs of `accel_core` without `done`, in the array
    out of the harness's register stage. -/
structure CoreOut where
  rda_req : BitVec 1
  rda_addr : BitVec 4
  rdw_req : BitVec 1
  rdw_addr : BitVec 4
  wr_valid : BitVec 1
  wr_addr : BitVec 4
  wr_data : BitVec 44

/-- The contents of the X (or W) memory: the word at an address of the tile in a row and column. -/
abbrev Mem := Nat → Nat → Nat → BitVec 16

/-- The array at the start of a cycle, by row and column. `s` is the router's state. The link registers: `xq r c`
    (`wq r c`, `yw r c`) holds what router `(r, c)` sent toward the X (W, Y) port in the previous cycle; `xr r c`
    (`wr r c`) holds the X (W) response that router `(r, c)` receives in this cycle, so `xr r 0` (`wr 0 c`) is the
    read register of the memory port. The rest is the testbench's bookkeeping: the outstanding reads of a tile
    (oldest first), the writes its router accepted, and the writes the Y port stored for it. -/
structure Grid (σ : Type) where
  s : Nat → Nat → σ
  xq : Nat → Nat → Flit (BitVec 4)
  xr : Nat → Nat → Flit (BitVec 16)
  wq : Nat → Nat → Flit (BitVec 4)
  wr : Nat → Nat → Flit (BitVec 16)
  yw : Nat → Nat → Flit (BitVec 4 × BitVec 44)
  qa : Nat → Nat → List Nat
  qw : Nat → Nat → List Nat
  acc : Nat → Nat → List (Nat × BitVec 44)
  del : Nat → Nat → List (Nat × BitVec 44)

variable {σ : Type}

/-- The inputs of router `(r, c)`: its core, and the link registers of its neighbours. A router at the far end of
    a line has no neighbour there and sees no flit. -/
def routerIn (g : Grid σ) (tr : Nat → Nat → CoreOut) (r c : Nat) : Inputs :=
  let xq : Flit (BitVec 4) := if c + 1 < 4 then g.xq r (c + 1) else ⟨0, 0, 0⟩
  let wq : Flit (BitVec 4) := if r + 1 < 4 then g.wq (r + 1) c else ⟨0, 0, 0⟩
  let yw : Flit (BitVec 4 × BitVec 44) := if 0 < c then g.yw r (c - 1) else ⟨0, 0, (0, 0)⟩
  { c_rda_req := (tr r c).rda_req, c_rda_addr := (tr r c).rda_addr,
    c_rdw_req := (tr r c).rdw_req, c_rdw_addr := (tr r c).rdw_addr,
    c_wr_valid := (tr r c).wr_valid, c_wr_addr := (tr r c).wr_addr, c_wr_data := (tr r c).wr_data,
    xq_i_valid := xq.valid, xq_i_hop := xq.hop, xq_i_addr := xq.pay,
    xr_i_valid := (g.xr r c).valid, xr_i_hop := (g.xr r c).hop, xr_i_data := (g.xr r c).pay,
    wq_i_valid := wq.valid, wq_i_hop := wq.hop, wq_i_addr := wq.pay,
    wr_i_valid := (g.wr r c).valid, wr_i_hop := (g.wr r c).hop, wr_i_data := (g.wr r c).pay,
    yw_i_valid := yw.valid, yw_i_hop := yw.hop, yw_i_addr := yw.pay.1, yw_i_data := yw.pay.2 }

/-- One clock edge. Every router steps and every link register takes what its router drives. The X port of row `r`
    answers the request in `xq r 0` with the word of the tile in column `hop`; the W port of column `c` answers the
    request in `wq 0 c` with the word of the tile in row `hop`; the Y port of row `r` stores the write in `yw r 3`
    for the tile in column `3 - hop`. A response to the core removes the tile's oldest outstanding read, a request
    of the core joins the queue; a write with `wr_valid` and `wr_ready` is accepted. -/
def step (m : Machine Inputs Outputs σ) (xmem wmem : Mem) (g : Grid σ) (tr : Nat → Nat → CoreOut) : Grid σ :=
  let o := fun r c => m.out (g.s r c) (routerIn g tr r c)
  { s := fun r c => m.next (g.s r c) (routerIn g tr r c),
    xq := fun r c => ⟨(o r c).xq_o_valid, (o r c).xq_o_hop, (o r c).xq_o_addr⟩,
    xr := fun r c => match c with
      | 0 => ⟨(g.xq r 0).valid, (g.xq r 0).hop, xmem r (g.xq r 0).hop.toNat (g.xq r 0).pay.toNat⟩
      | c + 1 => ⟨(o r c).xr_o_valid, (o r c).xr_o_hop, (o r c).xr_o_data⟩,
    wq := fun r c => ⟨(o r c).wq_o_valid, (o r c).wq_o_hop, (o r c).wq_o_addr⟩,
    wr := fun r c => match r with
      | 0 => ⟨(g.wq 0 c).valid, (g.wq 0 c).hop, wmem (g.wq 0 c).hop.toNat c (g.wq 0 c).pay.toNat⟩
      | r + 1 => ⟨(o r c).wr_o_valid, (o r c).wr_o_hop, (o r c).wr_o_data⟩,
    yw := fun r c => ⟨(o r c).yw_o_valid, (o r c).yw_o_hop, ((o r c).yw_o_addr, (o r c).yw_o_data)⟩,
    qa := fun r c => (if (o r c).c_rda_valid = 1#1 then (g.qa r c).tail else g.qa r c) ++
      (if (tr r c).rda_req = 1#1 then [(tr r c).rda_addr.toNat] else []),
    qw := fun r c => (if (o r c).c_rdw_valid = 1#1 then (g.qw r c).tail else g.qw r c) ++
      (if (tr r c).rdw_req = 1#1 then [(tr r c).rdw_addr.toNat] else []),
    acc := fun r c => g.acc r c ++
      (if (tr r c).wr_valid = 1#1 ∧ (o r c).c_wr_ready = 1#1 then [((tr r c).wr_addr.toNat, (tr r c).wr_data)] else []),
    del := fun r c => g.del r c ++
      (if (g.yw r 3).valid = 1#1 ∧ (g.yw r 3).hop.toNat + c = 3 then [((g.yw r 3).pay.1.toNat, (g.yw r 3).pay.2)]
       else []) }

/-- Reset: every router in its reset state, no flit on any link, nothing outstanding. -/
def init (m : Machine Inputs Outputs σ) : Grid σ :=
  { s := fun _ _ => m.init, xq := fun _ _ => ⟨0, 0, 0⟩, xr := fun _ _ => ⟨0, 0, 0⟩, wq := fun _ _ => ⟨0, 0, 0⟩,
    wr := fun _ _ => ⟨0, 0, 0⟩, yw := fun _ _ => ⟨0, 0, (0, 0)⟩, qa := fun _ _ => [], qw := fun _ _ => [],
    acc := fun _ _ => [], del := fun _ _ => [] }

/-- The array after `t` cycles of the traffic `env` (cycle, row, column). -/
def run (m : Machine Inputs Outputs σ) (xmem wmem : Mem) (env : Nat → Nat → Nat → CoreOut) : Nat → Grid σ
  | 0 => init m
  | t + 1 => step m xmem wmem (run m xmem wmem env t) (env t)

/-- What router `(r, c)` drives in cycle `t`. -/
def outAt (m : Machine Inputs Outputs σ) (xmem wmem : Mem) (env : Nat → Nat → Nat → CoreOut) (t r c : Nat) : Outputs :=
  m.out ((run m xmem wmem env t).s r c) (routerIn (run m xmem wmem env t) (env t) r c)

/-- The rely: every core keeps C1, at most two outstanding requests per read channel in every cycle. -/
def KeepsC1 (m : Machine Inputs Outputs σ) (xmem wmem : Mem) (env : Nat → Nat → Nat → CoreOut) : Prop :=
  ∀ t r c, r < 4 → c < 4 →
    ((run m xmem wmem env t).qa r c).length ≤ 2 ∧ ((run m xmem wmem env t).qw r c).length ≤ 2

/-- The guarantee for the tile in row `r`, column `c`, with the windows `d_p` (reads, `wr_ready`) and `dy` (writes). -/
structure TileOK (d_p dy : Nat) (m : Machine Inputs Outputs σ) (xmem wmem : Mem) (env : Nat → Nat → Nat → CoreOut)
    (r c : Nat) : Prop where
  /-- An X response answers the tile's oldest outstanding X read, with that word of the tile's X memory. -/
  rda_safe : ∀ t, (outAt m xmem wmem env t r c).c_rda_valid = 1#1 →
    ∃ a rest, (run m xmem wmem env t).qa r c = a :: rest ∧ (outAt m xmem wmem env t r c).c_rda_data = xmem r c a
  /-- The same for W. -/
  rdw_safe : ∀ t, (outAt m xmem wmem env t r c).c_rdw_valid = 1#1 →
    ∃ a rest, (run m xmem wmem env t).qw r c = a :: rest ∧ (outAt m xmem wmem env t r c).c_rdw_data = wmem r c a
  /-- In every `d_p` consecutive cycles there is one with an X response, or with no X read outstanding. -/
  rda_live : ∀ t, ∃ u, t ≤ u ∧ u < t + d_p ∧
    ((run m xmem wmem env u).qa r c = [] ∨ (outAt m xmem wmem env u r c).c_rda_valid = 1#1)
  /-- The same for W. -/
  rdw_live : ∀ t, ∃ u, t ≤ u ∧ u < t + d_p ∧
    ((run m xmem wmem env u).qw r c = [] ∨ (outAt m xmem wmem env u r c).c_rdw_valid = 1#1)
  /-- In every `d_p` consecutive cycles `wr_ready` is high at least once. -/
  wr_live : ∀ t, ∃ u, t ≤ u ∧ u < t + d_p ∧ (outAt m xmem wmem env u r c).c_wr_ready = 1#1
  /-- The Y port stores only writes the router accepted from this tile, in the order of acceptance. -/
  wr_safe : ∀ t, (run m xmem wmem env t).del r c <+: (run m xmem wmem env t).acc r c
  /-- Every accepted write is stored within `dy` cycles. -/
  wr_done : ∀ t, (run m xmem wmem env t).acc r c <+: (run m xmem wmem env (t + dy)).del r c

/-- The router contract with the windows `d_p` and `dy`: for all memory contents and every traffic that keeps C1, every
    tile of the array gets its guarantee. -/
def Contract (d_p dy : Nat) (m : Machine Inputs Outputs σ) : Prop :=
  ∀ xmem wmem env, KeepsC1 m xmem wmem env → ∀ r c, r < 4 → c < 4 → TileOK d_p dy m xmem wmem env r c

/-- A router that keeps its windows keeps every longer window. -/
theorem Contract.mono {d_p dy d_p' dy' : Nat} {m : Machine Inputs Outputs σ} (h : Contract d_p dy m) (hd : d_p ≤ d_p')
    (hy : dy ≤ dy') : Contract d_p' dy' m := by
  intro xmem wmem env hk r c hr hc
  have g := h xmem wmem env hk r c hr hc
  have app : ∀ t, (run m xmem wmem env t).del r c <+: (run m xmem wmem env (t + 1)).del r c := fun t => by
    simp only [run, step]; exact List.prefix_append _ _
  have mono : ∀ k t, (run m xmem wmem env t).del r c <+: (run m xmem wmem env (t + k)).del r c := by
    intro k; induction k with
    | zero => intro t; exact List.prefix_refl _
    | succ k ih => intro t; exact List.IsPrefix.trans (ih t) (app (t + k))
  refine ⟨g.rda_safe, g.rdw_safe, fun t => ?_, fun t => ?_, fun t => ?_, g.wr_safe, fun t => ?_⟩
  · obtain ⟨u, a, b, e⟩ := g.rda_live t; exact ⟨u, a, by omega, e⟩
  · obtain ⟨u, a, b, e⟩ := g.rdw_live t; exact ⟨u, a, by omega, e⟩
  · obtain ⟨u, a, b, e⟩ := g.wr_live t; exact ⟨u, a, by omega, e⟩
  · have e : t + dy' = t + dy + (dy' - dy) := by omega
    rw [e]; exact List.IsPrefix.trans (g.wr_done t) (mono _ _)

end RouterGrid
