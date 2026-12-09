import Definitions.Def_Foundations_CW_TapeCost

open SigabaNeo Foundations

theorem solution (pM : MAC.Params) (pF : PRF.Params)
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
  obtain ⟨impl,hi,hc,hcorr,hsec⟩ := CWR.Tape.secure_fixed pM pF hashKeyLen eps hImpl fImpl
  refine ⟨impl,hi,hc,hcorr,fun hk hw hs hd he hl hε hm hn => hsec hk hw hs hd he ?_ hε hm hn⟩
  apply le_trans _ hl
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  exact (CWR.Tape.KB_le pM pF hashKeyLen eps).trans (CWR.Tape.growth.bound _)
