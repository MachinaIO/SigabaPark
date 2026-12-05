import Definitions.Def_Foundations_GeneralLamportFamily

open Foundations GeneralLamport

theorem solution :
    ∀ q : ℕ → Experiment, SequenceBudgets.PolyBounded (fun t => ((q t).n : ℝ)) →
    DecayBudget.Small (fun t => (q t).invertProb) → DecayBudget.Small (fun t => (q t).distinguishAdv) →
    DecayBudget.Small (fun t => (q t).forgeProb) := by
  exact secure
