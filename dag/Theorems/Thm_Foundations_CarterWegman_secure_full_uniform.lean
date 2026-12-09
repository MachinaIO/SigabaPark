import Definitions.Def_Foundations_CW_TapeCost

open SigabaNeo Foundations

/-- The cost of the tape reduction is polynomial in the encoded lengths and hash cost.
Its coefficient is polyFactor 1 and its degree bound is 86. Increasing the PRF security
level eventually satisfies the reduction inequality with the remaining lengths fixed.
The implementation uses the existing construction and its named implementation-cost bound. -/
theorem Foundations.CarterWegman.secure_full_uniform (pM : MAC.Params) (pF : PRF.Params)
    (hashKeyLen : ℕ) (eps : ℚ) (hImpl : Impl UHF.sig) (fImpl : Impl PRF.sig) :
    ∃ impl : Impl MAC.sig,
      CarterWegman.IsCWImpl pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF hImpl fImpl impl ∧
      MAC.cost impl ≤ CWM.costK pM pF hashKeyLen eps * (UHF.cost hImpl + PRF.cost fImpl) ^ 12 ∧
      MAC.Correct pM impl ∧
      (pM.keyLen = hashKeyLen + pF.keyLen → PRF.WellFormed pF fImpl → PRF.Secure pF fImpl →
        UHF.EpsDUF (CarterWegman.dufParams pM pF hashKeyLen eps) hImpl → 0 ≤ eps →
        2 ^ (2 * pM.secBits + 4) * (CWR.Tape.polyFactor 1 *
          (CWR.Tape.inputSize pM { pF with secBits := 0 } hashKeyLen eps + 1) ^ 86 *
          (UHF.cost hImpl + 1) ^ 6) ≤ 2 ^ pF.secBits →
        2 ^ (pM.secBits + 2) * eps ≤ 1 → pM.secBits + 2 ≤ pF.outLen →
        2 * pM.secBits + 1 ≤ pF.inLen → MAC.Secure pM impl) := by
  sorry
