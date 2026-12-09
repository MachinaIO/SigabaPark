import Definitions.Def_Foundations_Impl_CarterWegman

open SigabaNeo Foundations

theorem Foundations.CarterWegman.secure_full_poly (pM : MAC.Params) (pF : PRF.Params)
    (hashKeyLen : ℕ) (eps : ℚ) :
    ∃ C R d e : ℕ, ∀ (hImpl : Impl UHF.sig) (fImpl : Impl PRF.sig), ∃ impl : Impl MAC.sig,
      CarterWegman.IsCWImpl pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF hImpl fImpl impl ∧
      MAC.cost impl ≤ C * (UHF.cost hImpl + PRF.cost fImpl) ^ d ∧
      MAC.Correct pM impl ∧
      (pM.keyLen = hashKeyLen + pF.keyLen → PRF.WellFormed pF fImpl → PRF.Secure pF fImpl →
        UHF.EpsDUF (CarterWegman.dufParams pM pF hashKeyLen eps) hImpl → 0 ≤ eps →
        2 ^ (2 * pM.secBits + 4) * (R * (UHF.cost hImpl + 1) ^ e) ≤ 2 ^ pF.secBits →
        2 ^ (pM.secBits + 2) * eps ≤ 1 → pM.secBits + 2 ≤ pF.outLen →
        2 * pM.secBits + 1 ≤ pF.inLen → MAC.Secure pM impl) := by
  sorry
