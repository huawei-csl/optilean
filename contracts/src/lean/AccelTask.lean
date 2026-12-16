import SpireSemantics
import Interface
open SpireSemantics Interface

/-! # Task-level contract of the accelerator slot `accel_core` (SPEC.md), at T = D = D' = 8, n = 4, w = 4

The paper's Eq. (task): on every input, `done` rises, and at the first cycle it is high the output memory holds
`F(x) = X · W`. Here the environment is not one fixed testbench but every behaviour the protocol allows: each read
channel answers its requests in order, at most one per cycle, at least one cycle after the request, after any delay;
`wr_ready` is arbitrary; read data is arbitrary while `valid` is low. An environment is a sequence of `Choice`s, and the
contract quantifies over all of them. Liveness needs the usual fairness assumption: every channel is served
infinitely often. The deterministic and the random environment of `tb.sv` are two such sequences.

The statement mentions only the slot's ports (`Interface`) and a machine over them, so it applies to every candidate
of the slot, not only to the golden. -/
namespace AccelTask

/-- A matrix of signed 4-bit elements (two's complement), by row and column. -/
abbrev Mat := Nat → Nat → BitVec 4

def isum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => isum k f + f k

/-- `Y[i][j]` as an 11-bit two's-complement pattern of the exact integer `Σ_l X[i][l] · W[l][j]`
    (`w_acc = 2w + log₂ D = 11` bits suffice, so this is the integer itself). -/
def yElem (X W : Mat) (i j : Nat) : BitVec 11 := BitVec.ofInt 11 (isum 8 fun l => (X i l).toInt * (W l j).toInt)

/-! Words are tile rows, element 0 in the low bits; the word at address `a` holds row `a / 2`, columns
`4 · (a % 2) ..< 4 · (a % 2) + 4` (all three matrices have 8 columns, so 2 words per row). -/
def xWord (X : Mat) (a : Nat) : BitVec 16 :=
  X (a / 2) (4 * (a % 2) + 3) ++ X (a / 2) (4 * (a % 2) + 2) ++ X (a / 2) (4 * (a % 2) + 1) ++ X (a / 2) (4 * (a % 2))
def wWord (W : Mat) (a : Nat) : BitVec 16 :=
  W (a / 2) (4 * (a % 2) + 3) ++ W (a / 2) (4 * (a % 2) + 2) ++ W (a / 2) (4 * (a % 2) + 1) ++ W (a / 2) (4 * (a % 2))
def yWord (X W : Mat) (a : Nat) : BitVec 44 :=
  yElem X W (a / 2) (4 * (a % 2) + 3) ++ yElem X W (a / 2) (4 * (a % 2) + 2) ++
  yElem X W (a / 2) (4 * (a % 2) + 1) ++ yElem X W (a / 2) (4 * (a % 2))

/-- What the environment does in one cycle: answer the oldest outstanding X (W) request now or not, accept writes
    or not, and the data it drives while `valid` is low. -/
structure Choice where
  da : Bool
  dw : Bool
  rdy : Bool
  ga : BitVec 16
  gw : BitVec 16

/-- The testbench at the start of a cycle: the design's state, the outstanding requests (oldest first), and the
    output memory. -/
structure World (σ : Type) where
  s : σ
  qa : List Nat
  qw : List Nat
  y : Nat → Option (BitVec 44)

variable {σ : Type}

/-- Answer the oldest outstanding request on a channel this cycle. -/
def deliver (d : Bool) (q : List Nat) : Bool := d && !q.isEmpty

def inputs (X W : Mat) (w : World σ) (c : Choice) : Inputs :=
  { rda_valid := BitVec.ofBool (deliver c.da w.qa),
    rda_data := if deliver c.da w.qa then xWord X (w.qa.headD 0) else c.ga,
    rdw_valid := BitVec.ofBool (deliver c.dw w.qw),
    rdw_data := if deliver c.dw w.qw then wWord W (w.qw.headD 0) else c.gw,
    wr_ready := BitVec.ofBool c.rdy }

/-- One clock edge: the design steps; answered requests leave their queue, new ones join it; a write with
    `wr_valid` and `wr_ready` is committed. -/
def step (m : Machine Inputs Outputs σ) (X W : Mat) (w : World σ) (c : Choice) : World σ :=
  let i := inputs X W w c
  let o := m.out w.s i
  { s := m.next w.s i,
    qa := (if deliver c.da w.qa then w.qa.tail else w.qa) ++ (if o.rda_req = 1#1 then [o.rda_addr.toNat] else []),
    qw := (if deliver c.dw w.qw then w.qw.tail else w.qw) ++ (if o.rdw_req = 1#1 then [o.rdw_addr.toNat] else []),
    y := fun a => if o.wr_valid = 1#1 ∧ c.rdy = true ∧ a = o.wr_addr.toNat then some o.wr_data else w.y a }

def run (m : Machine Inputs Outputs σ) (X W : Mat) (env : Nat → Choice) : Nat → World σ
  | 0 => { s := m.init, qa := [], qw := [], y := fun _ => none }
  | t + 1 => step m X W (run m X W env t) (env t)

/-- `done` is high in cycle `t`. -/
def DoneAt (m : Machine Inputs Outputs σ) (X W : Mat) (env : Nat → Choice) (t : Nat) : Prop :=
  (m.out (run m X W env t).s (inputs X W (run m X W env t) (env t))).done = 1#1

/-- Safety: at the first cycle `done` is high, every word of the output memory holds `X · W`. -/
def Safe (m : Machine Inputs Outputs σ) : Prop :=
  ∀ X W env t, DoneAt m X W env t → (∀ u, u < t → ¬ DoneAt m X W env u) →
    ∀ a, a < 16 → (run m X W env t).y a = some (yWord X W a)

/-- Every channel is served infinitely often. -/
def Fair (env : Nat → Choice) : Prop :=
  (∀ t, ∃ u, t ≤ u ∧ (env u).da = true) ∧ (∀ t, ∃ u, t ≤ u ∧ (env u).dw = true) ∧
  (∀ t, ∃ u, t ≤ u ∧ (env u).rdy = true)

/-- Liveness: under a fair environment `done` rises. -/
def Live (m : Machine Inputs Outputs σ) : Prop := ∀ X W env, Fair env → ∃ t, DoneAt m X W env t

/-- Eq. (task) for every protocol-conforming environment. -/
def TaskCorrect (m : Machine Inputs Outputs σ) : Prop := Safe m ∧ Live m

end AccelTask
