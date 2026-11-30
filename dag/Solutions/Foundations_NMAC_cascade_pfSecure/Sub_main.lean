import Definitions.Def_Foundations_Cascade_Final
import Theorems.Thm_Foundations_NMAC_cascade_pfSecure_uniform

open SigabaNeo Foundations

theorem solution (kappa n ell : ℕ) :
    ∃ C F a e : ℕ, ∀ (secBits secBits' : ℕ) (f : Impl PRF.sig)
      (F' : List Bool → List Bool → List Bool),
      NMAC.Computes (NMAC.prfP secBits kappa n) f F' →
      PRF.WellFormed (NMAC.prfP secBits kappa n) f →
      ∃ impl : Impl PRF.sig, NMAC.IsCascade (NMAC.prfP secBits kappa n) ell secBits' F' impl ∧
        PRF.cost impl ≤ C * ((secBits + secBits' + 1) * PRF.cost f) ^ e ∧
        (PRF.Secure (NMAC.prfP secBits kappa n) f →
          2 ^ (a * secBits') * (F * ((secBits + 1) * PRF.cost f) ^ e) ≤ 2 ^ secBits →
          PrefixFreePRF.PrefixFreeSecure
            (NMAC.cascadeParams (NMAC.prfP secBits kappa n) ell secBits') impl) :=
  Cascade.pfSecure_node_of NMAC.cascade_pfSecure_uniform kappa n ell
