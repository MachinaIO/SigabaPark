import Definitions.Def_Foundations_SequenceBudgets

open Foundations DecayBudget SequenceBudgets

theorem Foundations.DecayBudget.sequence_closure (e f Q R : ℕ → ℝ) (he : Small e) (hf : Small f)
    (hQ : PolyBounded Q) (hR : PolyBounded R) :
    Small (e+f) ∧ PolyBounded (Q+R) ∧ PolyBounded (Q*R) ∧ Small (Q*e) := by
  sorry
