import Definitions.Def_Foundations_NMAC_BoundedLaw

open SigabaNeo Foundations

theorem Foundations.NMAC.reductions_exist_uniformB :
    ∃ c e : ℕ, ∀ (kappa n ell secBits secBits' : ℕ) (fpad : List Bool)
      (f : Impl PRF.sig) (F' : List Bool → List Bool → List Bool),
      kappa + fpad.length = n → 1 ≤ n →
      NMAC.Computes (NMAC.prfP secBits kappa n) f F' →
      PRF.WellFormed (NMAC.prfP secBits kappa n) f →
      ∀ A : Machine 1, ∃ B₁ B₂ : Machine 1,
        NMAC.Red1Law secBits kappa n ell secBits' fpad F' A B₁ ∧
        NMAC.Red2LawB secBits kappa n ell secBits' (Nat.log 2 A.time + 1) A B₂ ∧
        B₁.cost ≤ c * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f * A.cost) ^ e ∧
        B₂.cost ≤ c * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f * A.cost) ^ e := by
  sorry
