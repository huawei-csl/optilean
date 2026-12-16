import AccelTask
open SpireSemantics Interface AccelTask

/-! # Contract C1 of `accel_core`: a declared issuing capability (credit limit)

The core runs as one of N identical cores behind a shared memory system, which sizes its per-core queues and each
core's share of the bandwidth for N cores times C requests per channel. A core with more than C requests outstanding
on a channel takes the others' share. C1 is that declaration, proved per candidate: in every cycle, for every input
and every environment the protocol allows (AccelTask: any latency, any write backpressure; no fairness needed), at
most C requests per read channel are outstanding.

`(run m X W env t).qa` are the X requests outstanding at the start of cycle `t`: issued in an earlier cycle and not yet
answered. So the bound counts the previous cycle's request and frees a credit in the cycle its response arrives: a
request in a cycle in which C are outstanding is allowed exactly when a response on that channel arrives in that
cycle. This is the count the testbench checks. -/
namespace AccelCredit

variable {σ : Type}

/-- At most `C` outstanding requests per read channel, in every cycle. -/
def CreditLimit (C : Nat) (m : Machine Inputs Outputs σ) : Prop :=
  ∀ X W env t, (run m X W env t).qa.length ≤ C ∧ (run m X W env t).qw.length ≤ C

/-- The slot's contract under C1: the task, and at most two outstanding requests per read channel. -/
def Contract (m : Machine Inputs Outputs σ) : Prop := TaskCorrect m ∧ CreditLimit 2 m

end AccelCredit
