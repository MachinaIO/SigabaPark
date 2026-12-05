import Definitions.Def_Foundations_PKE_HybridDriverCost

open SigabaNeo Foundations

theorem Foundations.PKE.HybridRelay.routines_exist_polyE :
    ∃ K d e : ℕ, ∀ (p : PKE.Params) (impl : Impl PKE.sig) (A : Machine 2) (j : ℕ), j < A.time →
      ∃ R : PKE.HybridRelay.Routines p impl A j,
        PKE.HybridRelay.resources R ≤ K * (p.secBits + (encFinset p.msgLens).length +
          PKE.cost impl + 1) ^ d * A.cost ^ e := by
  sorry
