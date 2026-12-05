import Definitions.Def_Foundations_NMAC_Final
import Theorems.Thm_Foundations_NMAC_secure_uniform

open SigabaNeo Foundations

open SigabaNeo Foundations

theorem solution (kappa n ell : ℕ) (fpad : List Bool)
    (hpad : kappa + fpad.length = n) :
    ∃ C F a e : ℕ, ∀ (secBits secBits' : ℕ) (f : Impl PRF.sig)
      (F' : List Bool → List Bool → List Bool),
      NMAC.Computes (NMAC.prfP secBits kappa n) f F' →
      PRF.WellFormed (NMAC.prfP secBits kappa n) f →
      ∃ impl : Impl PRF.sig, NMAC.IsNMAC (NMAC.prfP secBits kappa n) ell secBits' fpad F' impl ∧
        PRF.cost impl ≤ C * ((secBits + secBits' + 1) * PRF.cost f) ^ e ∧
        (PRF.Secure (NMAC.prfP secBits kappa n) f →
          2 ^ (a * secBits') * (F * ((secBits + 1) * PRF.cost f) ^ e) ≤ 2 ^ secBits →
          2 ^ (a * secBits') * (ell + 1) ≤ 2 ^ kappa →
          VarPRF.Secure (NMAC.nmacParams (NMAC.prfP secBits kappa n) ell secBits') impl) :=
  NMAC.secure_node_of NMAC.secure_uniform kappa n ell fpad hpad
