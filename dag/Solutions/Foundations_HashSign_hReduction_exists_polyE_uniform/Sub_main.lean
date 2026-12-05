import Definitions.Def_Foundations_HashSign_Uniform
import Theorems.Thm_Foundations_HashSign_hHandler_exists_uniform
import Theorems.Thm_Foundations_HashSign_hPre_exists_uniform
import Theorems.Thm_Foundations_HashSign_hPost_exists_uniform

open SigabaNeo Foundations

theorem solution :
    ∃ K D d e : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine,
      HashSign.HReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * (secBits + (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D * (Signature.cost s + CRHash.cost hI) ^ d * A.cost ^ e :=
  by
  obtain ⟨c₁, D₁, d₁, h₁⟩ := HashSign.hHandler_exists_uniform
  obtain ⟨c₂, D₂, d₂, h₂⟩ := HashSign.hPre_exists_uniform
  obtain ⟨c₃, D₃, d₃, h₃⟩ := HashSign.hPost_exists_uniform
  exact HashSignU.hReduction_of_specs_uniform h₁ h₂ h₃
