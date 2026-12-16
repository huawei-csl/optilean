import Spec
import AccelProof
open SpireSemantics Interface AccelTask GoldenCircuit AccelCircuit AccelProof AccelCredit

/-! # The golden `accel_core` meets C1 (AccelCredit.Contract)

The golden requests one row per channel and waits for it, so at most one request per channel is outstanding. The
proof carries `qa.length ≤ 1 ∧ qw.length ≤ 1` along the task invariant `Inv` (AccelProof): a request is issued only in
the issue state (the circuit fact `out_rda_req`), where `Inv` says both queues are empty; in every other state no
request joins a queue. -/
namespace AccelCreditProof

theorem issue_queues {X W : Mat} {w : World State} (h : Inv X W w) (hs : w.s.state = 0#3) : w.qa = [] ∧ w.qw = [] := by
  rcases h with ⟨-, hqa, hqw, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact ⟨hqa, hqw⟩
  all_goals (rw [hs] at h1; exact absurd h1 (by decide))

/-- A queue after one step: at most one request joins, and only if the design requests. -/
theorem len_step (q : List Nat) (d : Bool) (p : Prop) [Decidable p] (a : Nat) :
    ((if d then q.tail else q) ++ (if p then [a] else [])).length ≤ q.length + (if p then 1 else 0) := by
  by_cases hp : p <;> cases d <;> simp [hp] <;> omega

theorem credit_step (X W : Mat) (w : World State) (c : Choice) (h : Inv X W w) (ha : w.qa.length ≤ 1)
    (hw : w.qw.length ≤ 1) : (step M X W w c).qa.length ≤ 1 ∧ (step M X W w c).qw.length ≤ 1 := by
  rw [step_qa, step_qw]
  by_cases hs : w.s.state = 0#3
  · obtain ⟨hqa, hqw⟩ := issue_queues h hs
    rw [hqa, hqw]
    constructor <;> (refine Nat.le_trans (len_step _ _ _ _) ?_; split <;> simp)
  · have hra : (out w.s (inputs X W w c)).rda_req = 0#1 := by rw [out_rda_req, if_neg hs]
    have hrw : (out w.s (inputs X W w c)).rdw_req = 0#1 := by rw [out_rdw_req, if_neg hs]
    constructor
    · refine Nat.le_trans (len_step _ _ _ _) ?_; rw [hra]; simp; omega
    · refine Nat.le_trans (len_step _ _ _ _) ?_; rw [hrw]; simp; omega

theorem credit_run (X W : Mat) (env : Nat → Choice) :
    ∀ t, (run M X W env t).qa.length ≤ 1 ∧ (run M X W env t).qw.length ≤ 1
  | 0 => by simp [run]
  | t + 1 => credit_step X W _ (env t) (inv_run X W env t) (credit_run X W env t).1 (credit_run X W env t).2

/-- At most one outstanding request per channel, so within the limit of two. -/
theorem golden_credit : CreditLimit 2 GoldenCircuit.machine := fun X W env t =>
  ⟨Nat.le_trans (credit_run X W env t).1 (by decide), Nat.le_trans (credit_run X W env t).2 (by decide)⟩

/-- **The golden `accel_core` meets the C1 contract**: the task, and at most two outstanding requests per channel. -/
theorem golden_contract : Contract GoldenCircuit.machine := ⟨golden_correct, golden_credit⟩

end AccelCreditProof
