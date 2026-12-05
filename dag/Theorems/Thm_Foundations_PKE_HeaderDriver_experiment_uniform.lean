import Definitions.Def_Foundations_PKEHeaderDriverGame

open SigabaNeo Foundations Foundations.PKE Foundations.PKE.HeaderDriver Foundations.PKE.HeaderRelay

/-- The uniform-cost four-channel driver on the ordinary public-key view has exactly the authenticated-header experiment acceptance probability under the bounded joint oracle in either challenge world. -/
theorem Foundations.PKE.HeaderDriver.experiment_uniform :
    ∃ K e : ℕ, ∀ (p src : PKE.Params) (I : Impl PKE.sig) (D : ℕ) (A : Machine 2),
      Domain p src D → PKE.Correct src I →
      (driver (HybridRelay.viewCap src I) (HybridRelay.viewCap p I) A).cost ≤
        K*(HybridRelay.viewCap src I + HybridRelay.viewCap p I + A.cost + 1)^e ∧
      ∀ single b, outputsOne (execution p src I D single b A) =
        outputsOne (HeaderExperiment.game p src I D single b A) := by
  sorry
