import Definitions.Def_Foundations_PKEHeaderUniform

open SigabaNeo Cslib Foundations Foundations.PKE Foundations.PKE.HeaderDriver

theorem solution : ∃ K e : ℕ,∀ (p src : Params) (I : Impl sig) (D : ℕ) (single : Bool) (A : Machine 2),
    (reduce p src I D single A).cost ≤ K*(HybridRelay.viewCap p I+HybridRelay.viewCap src I+cost I+D+A.cost+1)^e ∧
    (HeaderRelay.Domain p src D → Correct src I → ∀ b,
      outputsOne (ccaExp src I single b (reduce p src I D single A))=outputsOne (HeaderExperiment.game p src I D single b A)) :=
  Foundations.PKE.HeaderBudget.uniform
