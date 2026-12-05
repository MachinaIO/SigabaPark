import Definitions.Def_Foundations_Impl_HashSign
import Theorems.Thm_Foundations_HashSign_hReduction_exists_poly

open SigabaNeo Foundations

theorem solution (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) :
    ∃ K d e : ℕ, ∀ (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine,
      HashSign.HReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * (Signature.cost s + CRHash.cost hI) ^ d * A.cost ^ e := by
  obtain ⟨K, d, h⟩ := HashSign.hReduction_exists_poly secBits pS pH
  refine ⟨K, d, 1, fun s hI A => ?_⟩
  obtain ⟨B, hB, hc⟩ := h s hI A
  exact ⟨B, hB, by rw [pow_one]; exact hc⟩
