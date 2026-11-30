import Definitions.Def_Foundations_NMAC_Uniform

open SigabaNeo Foundations

theorem Foundations.NMAC.impl_exists_uniform :
    ∃ C e : ℕ, ∀ (kappa n ell secBits secBits' : ℕ) (fpad : List Bool)
      (f : Impl PRF.sig) (F' : List Bool → List Bool → List Bool),
      kappa + fpad.length = n →
      NMAC.Computes (NMAC.prfP secBits kappa n) f F' →
      PRF.WellFormed (NMAC.prfP secBits kappa n) f →
      ∃ impl : Impl PRF.sig, NMAC.IsNMAC (NMAC.prfP secBits kappa n) ell secBits' fpad F' impl ∧
        PRF.cost impl ≤ C * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f) ^ e := by
  sorry
