import Definitions.Def_Foundations_Impl_EtM
import Definitions.Def_Foundations_EtM_Machines
import Definitions.Def_Foundations_EtM_RedCost

open SigabaNeo Foundations

/-- Uniform (explicit) form of Boneh–Shoup Theorem 9.2 (encrypt-then-MAC), replacing the
quantifier order `∀ λ pE pM, ∃ K R d` of `Foundations.EtM.secure_full_poly` (and
`secure_full`).

There is no existential constant: the implementation is `EtMM.impl` with cost at most
`EtMM.costK λ pE pM · (cost e + cost mac)^16`; the CPA adversary `B_cpa` and the MAC forger
`B_mac` have cost at most `EtMR.KCPA λ pE pM · (cost e + cost mac)^6 · cost A` and
`EtMR.KCI λ pE pM · (cost e + cost mac)^6 · cost A` (`Def_Foundations_EtM_RedCost`); these named
factors and the exponent `6` appear verbatim in the security hypotheses. Non-vacuity: the
factors are fixed terms (not chosen by the prover) built from the sizes and clocks of the handler
routines and the lengths of the parameter words, and the exponent of the implementation costs is
the absolute constant `6`. If the factors are polynomial in the lengths of the parameters (as
their construction suggests; not proved here), then for `e`, `mac` of polynomial cost the
hypotheses hold as soon as `pE.secBits, pM.secBits ≥ λ + O(log λ)`. -/
theorem Foundations.EtM.secure_full_uniform (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params)
    (e : Impl Cipher.sig) (mac : Impl MAC.sig) :
    ∃ impl : Impl AE.sig,
      EtM.IsEtMImpl secBits pE pM e mac impl ∧
      AE.cost impl ≤ EtMM.costK secBits pE pM * (Cipher.cost e + MAC.cost mac) ^ 16 ∧
      (Cipher.Correct pE e → MAC.Correct pM mac → EtM.CtIsMsg pE pM e →
        AE.Correct (EtM.params secBits pE pM) impl) ∧
      (CPACipher.CPASecure pE e →
        2 ^ secBits * (EtMR.KCPA secBits pE pM * (Cipher.cost e + MAC.cost mac) ^ 6) ≤
          2 ^ pE.secBits →
        AE.CPASecure (EtM.params secBits pE pM) impl) ∧
      (MAC.Secure pM mac → EtM.CtIsMsg pE pM e →
        2 ^ secBits * (EtMR.KCI secBits pE pM * (Cipher.cost e + MAC.cost mac) ^ 6) ≤
          2 ^ pM.secBits →
        AE.CISecure (EtM.params secBits pE pM) impl) := by
  sorry
