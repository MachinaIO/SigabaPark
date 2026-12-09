import Theorems.Thm_Foundations_PKE_HybridRelay_routines_exist_polyE

open SigabaNeo Foundations

theorem solution :
    ∃ K d e : ℕ, ∀ (p : PKE.Params) (impl : Impl PKE.sig) (A : Machine 2) (j : ℕ), j < A.time →
      ∃ B : Machine 2, PKE.HybLaw p impl A j B ∧
        B.cost ≤ K * (p.secBits + (encFinset p.msgLens).length + PKE.cost impl + 1) ^ d * A.cost ^ e := by
  obtain ⟨K, d, e, h⟩ := PKE.HybridRelay.routines_exist_polyE
  refine ⟨(HashSignS.factK 4 2 1 * K ^ 5) * (59 * HashSignS.factK 2 3 PKE.HybridRelay.clockC), d * 5 + 21, e * 5 + 21, ?_⟩
  intro p impl A j hj
  obtain ⟨R, hR⟩ := h p impl A j hj
  exact ⟨PKE.HybridRelay.machine R, PKE.HybridRelay.machine_law R,
    PKE.HybridRelay.cost_of_resources R hR⟩
