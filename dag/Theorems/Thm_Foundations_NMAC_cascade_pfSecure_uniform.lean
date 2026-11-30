import Definitions.Def_Foundations_Cascade_Final

open SigabaNeo Foundations

theorem Foundations.NMAC.cascade_pfSecure_uniform :
    ∃ C eI c e : ℕ, ∀ (kappa n ell secBits secBits' : ℕ) (f : Impl PRF.sig)
      (F' : List Bool → List Bool → List Bool),
      NMAC.Computes (NMAC.prfP secBits kappa n) f F' →
      PRF.WellFormed (NMAC.prfP secBits kappa n) f →
      ∃ impl : Impl PRF.sig, NMAC.IsCascade (NMAC.prfP secBits kappa n) ell secBits' F' impl ∧
        PRF.cost impl ≤ C * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f) ^ eI ∧
        (PRF.Secure (NMAC.prfP secBits kappa n) f →
          2 ^ ((e + 2) * secBits') * (16 * (ell + 1) ^ 2 * c *
            ((secBits + secBits' + kappa + n + 3 * ell + 2) * PRF.cost f) ^ e) ≤ 2 ^ secBits →
          PrefixFreePRF.PrefixFreeSecure
            (NMAC.cascadeParams (NMAC.prfP secBits kappa n) ell secBits') impl) := by
  sorry
