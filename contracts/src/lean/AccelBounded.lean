import AccelTask
open SpireSemantics Interface AccelTask

/-! # Contract C2 of `accel_core`: bounded response

The core runs as one of N identical cores behind a shared memory system. If every core keeps to its issuing
capability (C1) and the memory arbitrates FIFO or round-robin, each core's environment serves it within a bounded time
(proposal Sec. 18.1). `BoundedFair d` is that rely: in every window of `d` consecutive cycles, each read channel is
served (an outstanding request there gets its response) and `wr_ready` is high at least once. A request that is
answered within `d` cycles of its request always satisfies it (the testbench's latencies are 1..20 and its `wr_ready`
off-runs at most 19, so it is a `BoundedFair 20` environment). `BoundedFair` implies `Fair`.

C2 is the guarantee: under `BoundedFair 20`, `done` rises within `B` cycles, for every input. `B` is declared by the
candidate and is its certified worst case; the contract is the task plus that bound. -/
namespace AccelBounded

variable {σ : Type}

/-- In every `d` consecutive cycles: an X response, a W response (when one is outstanding), and `wr_ready` high. -/
def BoundedFair (d : Nat) (env : Nat → Choice) : Prop :=
  ∀ t, (∃ u, t ≤ u ∧ u < t + d ∧ (env u).da = true) ∧ (∃ u, t ≤ u ∧ u < t + d ∧ (env u).dw = true) ∧
    (∃ u, t ≤ u ∧ u < t + d ∧ (env u).rdy = true)

/-- `done` rises within `B` cycles in every `BoundedFair d` environment, for every input. -/
def DoneWithin (d B : Nat) (m : Machine Inputs Outputs σ) : Prop :=
  ∀ X W env, BoundedFair d env → ∃ t, t ≤ B ∧ DoneAt m X W env t

/-- The slot's contract under C2, for the declared bound `B`: the task, and `done` within `B` cycles under
    `BoundedFair 20`. -/
def Contract (B : Nat) (m : Machine Inputs Outputs σ) : Prop := TaskCorrect m ∧ DoneWithin 20 B m

end AccelBounded
