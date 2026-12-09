import Definitions.Def_Foundations_PKE_OneCCAtoCCA

open SigabaNeo Foundations

theorem Foundations.PKE.hybridReductions_exist_polyE :
    ∃ K d e : ℕ, ∀ (p : PKE.Params) (impl : Impl PKE.sig) (A : Machine 2) (j : ℕ), j < A.time →
      ∃ B : Machine 2, PKE.HybLaw p impl A j B ∧
        B.cost ≤ K * (p.secBits + (encFinset p.msgLens).length + PKE.cost impl + 1) ^ d * A.cost ^ e := by
  sorry
