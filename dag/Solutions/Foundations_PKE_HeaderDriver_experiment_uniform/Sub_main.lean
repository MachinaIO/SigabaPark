import Definitions.Def_Foundations_PKEHeaderDriverGame

open SigabaNeo Foundations Foundations.PKE Foundations.PKE.HeaderDriver Foundations.PKE.HeaderRelay

theorem solution :
    ∃ K e : ℕ, ∀ (p src : PKE.Params) (I : Impl PKE.sig) (D : ℕ) (A : Machine 2),
      Domain p src D → PKE.Correct src I →
      (driver (HybridRelay.viewCap src I) (HybridRelay.viewCap p I) A).cost ≤
        K*(HybridRelay.viewCap src I + HybridRelay.viewCap p I + A.cost + 1)^e ∧
      ∀ single b, outputsOne (execution p src I D single b A) =
        outputsOne (HeaderExperiment.game p src I D single b A) := by
  obtain ⟨K,e,h⟩ := HeaderDriver.cost_uniform
  exact ⟨K,e,fun p src I D A hd hc => ⟨h _ _ A,fun single b => acceptance p src I D single b A hd hc⟩⟩
