import Definitions.Def_Foundations_PKE_HybridResourceCertificate

open SigabaNeo Foundations

theorem solution :
    ∃ K d e : ℕ, ∀ (p : PKE.Params) (impl : Impl PKE.sig) (A : Machine 2) (j : ℕ), j < A.time →
      ∃ R : PKE.HybridRelay.Routines p impl A j,
        PKE.HybridRelay.resources R ≤ K * (p.secBits + (encFinset p.msgLens).length +
          PKE.cost impl + 1) ^ d * A.cost ^ e := by
  obtain ⟨K,d,h⟩ := PKE.HybridRelay.polyResources
  refine ⟨K,d,d,fun p impl A j hj => ⟨PKE.HybridRelay.routines p impl A j,?_⟩⟩
  have hR := h ⟨p,impl,A,j,hj⟩
  simpa only [PKE.HybridRelay.size,PKE.HybridRelay.schemeSize,mul_pow,← Nat.mul_assoc] using hR
