import Definitions.Def_Foundations_NMAC_BoundedSecurity
import Theorems.Thm_Foundations_NMAC_impl_exists_uniform
import Theorems.Thm_Foundations_NMAC_reductions_exist_uniformB
import Theorems.Thm_Foundations_Cascade_reduction_exists

open SigabaNeo Foundations

theorem solution :
    ∃ C eI c e a : ℕ, ∀ (kappa n ell secBits secBits' : ℕ) (fpad : List Bool)
      (f : Impl PRF.sig) (F' : List Bool → List Bool → List Bool),
      kappa + fpad.length = n →
      NMAC.Computes (NMAC.prfP secBits kappa n) f F' →
      PRF.WellFormed (NMAC.prfP secBits kappa n) f →
      ∃ impl : Impl PRF.sig, NMAC.IsNMAC (NMAC.prfP secBits kappa n) ell secBits' fpad F' impl ∧
        PRF.cost impl ≤ C * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f) ^ eI ∧
        (PRF.Secure (NMAC.prfP secBits kappa n) f →
          2 ^ (a * secBits') * (c * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f) ^ e) ≤
            2 ^ secBits →
          2 ^ (a * secBits') ≤ 2 ^ kappa →
          VarPRF.Secure (NMAC.nmacParams (NMAC.prfP secBits kappa n) ell secBits') impl) :=
  NMAC.secure_uniform_ofB NMAC.impl_exists_uniform NMAC.reductions_exist_uniformB
    Cascade.reduction_exists
