import Definitions.Def_Foundations_HashSign_HMain
import Theorems.Thm_Foundations_HashSign_hHandler_exists
import Theorems.Thm_Foundations_HashSign_hPre_exists
import Theorems.Thm_Foundations_HashSign_hPost_exists

open SigabaNeo Foundations

theorem solution (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) :
    ∃ K d e : ℕ, ∀ (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine,
      HashSign.HReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * (Signature.cost s + CRHash.cost hI) ^ d * A.cost ^ e := by
  obtain ⟨c₁, d₁, h₁⟩ := HashSign.hHandler_exists secBits pS pH
  obtain ⟨c₂, d₂, h₂⟩ := HashSign.hPre_exists pS pH
  obtain ⟨c₃, d₃, h₃⟩ := HashSign.hPost_exists pH
  exact HashSignH.hReduction_of_specs secBits pS pH h₁ h₂ h₃
