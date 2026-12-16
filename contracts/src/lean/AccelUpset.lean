import AccelCredit
import AccelBounded
open SpireSemantics Interface AccelTask AccelCredit AccelBounded

/-! # Contract C3 of `accel_core`: C1 and C2 under a single register upset

The core has an extra output `err`: the core detected a fault and gives up. A run ends at the first cycle in which
`done` or `err` is high; if both are high in that cycle, it ended with `err`. An upset is a single register bit
inverted in any cycle before the run has ended. The contract is that of C1 and C2 for a declared bound `B`, with or
without an upset:

1. `done` means `Y = X · W`, with or without an upset (`Safe`, `UpsetSafe`), in every environment.
2. At most 2 requests per read channel are outstanding, in every environment: fault-free in every cycle
   (`CreditLimit`), after an upset until the run ends (`UpsetCredit`).
3. Under the shared memory system's guarantee `BoundedFair 20` the run ends within `B` cycles of its start. Fault-free
   it ends with `done`, and `err` stays low (`DoneNoErrWithin`); after an upset it ends with `err` or with `done`
   (`UpsetWithin`), and `err` is not required when the flip does no harm. Fault-free in a slower environment the core
   may give up with `err` (`Stops`, which replaces `TaskCorrect`'s liveness).

The upset is named through `flipBit`, which Spire's Lean bridge generates with the circuit (option `state_addressing`):
the candidate cannot choose which bits can flip. The circuit itself has no fault logic; the clauses flip the state of
the fault-free run at cycle `t` and run the unchanged machine from there. -/
namespace AccelUpset

variable {σ : Type}

/-- `err` is high in cycle `t`. -/
def ErrAt (m : Machine Inputs Outputs σ) (X W : Mat) (env : Nat → Choice) (t : Nat) : Prop :=
  (m.out (run m X W env t).s (inputs X W (run m X W env t) (env t))).err = 1#1

/-- The run continued from the world `w`, with the environment's choices `env 0, env 1, ...` from then on. -/
def runFrom (m : Machine Inputs Outputs σ) (X W : Mat) (env : Nat → Choice) (w : World σ) : Nat → World σ
  | 0 => w
  | j + 1 => step m X W (runFrom m X W env w j) (env j)

/-- `done` or `err` is high in cycle `j` of the run continued from `w`. -/
def StopsAt (m : Machine Inputs Outputs σ) (X W : Mat) (env : Nat → Choice) (w : World σ) (j : Nat) : Prop :=
  let o := m.out (runFrom m X W env w j).s (inputs X W (runFrom m X W env w j) (env j))
  o.done = 1#1 ∨ o.err = 1#1

/-- Fault-free, under any fair environment: the core stops. -/
def Stops (m : Machine Inputs Outputs σ) : Prop :=
  ∀ X W env, Fair env → ∃ t, DoneAt m X W env t ∨ ErrAt m X W env t

/-- Fault-free, under `BoundedFair 20`: `done` rises within `B` cycles, and `err` is low up to and including that
    cycle. -/
def DoneNoErrWithin (B : Nat) (m : Machine Inputs Outputs σ) : Prop :=
  ∀ X W env, BoundedFair 20 env → ∃ t, t ≤ B ∧ DoneAt m X W env t ∧ ∀ u, u ≤ t → ¬ ErrAt m X W env u

/-- The world of cycle `t` of the fault-free run, with register bit `k` inverted. -/
def upset (m : Machine Inputs Outputs σ) (flipBit : σ → Nat → σ) (X W : Mat) (env : Nat → Choice) (t k : Nat) :
    World σ :=
  { run m X W env t with s := flipBit (run m X W env t).s k }

/-- The fault-free run has not ended before cycle `t`. -/
def Running (m : Machine Inputs Outputs σ) (X W : Mat) (env : Nat → Choice) (t : Nat) : Prop :=
  ∀ u, u < t → ¬ DoneAt m X W env u ∧ ¬ ErrAt m X W env u

/-- **A run with an upset ends within `B` cycles of its start**: under `BoundedFair 20`, invert any one of the `n`
    register bits in any cycle `t` of a run that has not ended yet; the run ends in a cycle `t + j ≤ B`. -/
def UpsetWithin (m : Machine Inputs Outputs σ) (n : Nat) (flipBit : σ → Nat → σ) (B : Nat) : Prop :=
  ∀ X W env t k, k < n → BoundedFair 20 env → Running m X W env t →
    ∃ j, t + j ≤ B ∧ StopsAt m X W (fun u => env (t + u)) (upset m flipBit X W env t k) j

/-- **The credit limit holds after an upset**: invert any one of the `n` register bits in any cycle `t` of a run that
    has not ended yet, in any environment. At most `C` requests per read channel are outstanding at the start of every
    cycle from there, up to and including the cycle in which the run ends. -/
def UpsetCredit (C : Nat) (m : Machine Inputs Outputs σ) (n : Nat) (flipBit : σ → Nat → σ) : Prop :=
  ∀ X W env t k, k < n → Running m X W env t →
    ∀ j, (∀ i, i < j → ¬ StopsAt m X W (fun u => env (t + u)) (upset m flipBit X W env t k) i) →
      let w := runFrom m X W (fun u => env (t + u)) (upset m flipBit X W env t k) j
      w.qa.length ≤ C ∧ w.qw.length ≤ C

/-- **No wrong `done` after an upset**: invert any one of the `n` register bits in any cycle `t` of a run that has
    not ended yet, in any environment. At the first cycle from there in which `done` or `err` is high, `err` is high
    or every word of the output memory holds `X · W`. -/
def UpsetSafe (m : Machine Inputs Outputs σ) (n : Nat) (flipBit : σ → Nat → σ) : Prop :=
  ∀ X W env t k, k < n → Running m X W env t →
    ∀ j, StopsAt m X W (fun u => env (t + u)) (upset m flipBit X W env t k) j →
      (∀ i, i < j → ¬ StopsAt m X W (fun u => env (t + u)) (upset m flipBit X W env t k) i) →
      let w := runFrom m X W (fun u => env (t + u)) (upset m flipBit X W env t k) j
      (m.out w.s (inputs X W w (env (t + j)))).err = 1#1 ∨ ∀ a, a < 16 → w.y a = some (yWord X W a)

/-- The slot's contract under C3, for the declared bound `B` and a circuit with `n` state bits and its generated
    `flipBit`. -/
def Contract (B : Nat) (m : Machine Inputs Outputs σ) (n : Nat) (flipBit : σ → Nat → σ) : Prop :=
  Safe m ∧ Stops m ∧ CreditLimit 2 m ∧ DoneNoErrWithin B m ∧
    UpsetSafe m n flipBit ∧ UpsetCredit 2 m n flipBit ∧ UpsetWithin m n flipBit B

end AccelUpset
