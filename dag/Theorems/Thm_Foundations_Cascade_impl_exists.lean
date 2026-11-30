import Definitions.Def_Foundations_Cascade_Final

open SigabaNeo Foundations

theorem Foundations.Cascade.impl_exists :
    ∃ C e : ℕ, ∀ (kappa n ell secBits secBits' : ℕ) (f : Impl PRF.sig)
      (F' : List Bool → List Bool → List Bool),
      NMAC.Computes (NMAC.prfP secBits kappa n) f F' →
      PRF.WellFormed (NMAC.prfP secBits kappa n) f →
      ∃ impl : Impl PRF.sig, NMAC.IsCascade (NMAC.prfP secBits kappa n) ell secBits' F' impl ∧
        PRF.cost impl ≤ C * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f) ^ e := by
  sorry
