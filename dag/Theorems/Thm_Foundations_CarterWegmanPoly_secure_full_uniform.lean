import Definitions.Def_Foundations_CW_TapeCost

open SigabaNeo Foundations

/-- The cost of the tape reduction is polynomial in the encoded lengths and hash cost.
Its coefficient is polyFactor 1 and its degree bound is 86. Increasing the PRF security
level eventually satisfies the reduction inequality with the remaining lengths fixed.
The implementation uses the existing construction and its named implementation-cost bound. -/
theorem Foundations.CarterWegmanPoly.secure_full_uniform (secBits secBits' K ℓ keyLen inLen : ℕ)
    (hp : (2 ^ K - 1).Prime) (fImpl : Impl PRF.sig) :
    let pM := CarterWegmanPoly.macParams secBits K ℓ keyLen
    let pF := CarterWegmanPoly.prfParams secBits' keyLen inLen K
    let eps := (2 * (ℓ : ℚ) + 3) / 2^K
    let N := CarterWegmanPoly.dufN (CarterWegmanPoly.z2Params K ℓ) (ℓ * (K - 1))
    ∃ impl : Impl MAC.sig,
      CarterWegman.IsCWImpl pM
        (CarterWegmanPoly.z2Params K ℓ) pF
        (CarterWegmanPoly.dufImpl (CarterWegmanPoly.z2Params K ℓ) (ℓ * (K - 1))) fImpl impl ∧
      MAC.cost impl ≤
        CWM.costK pM pF (2*K) eps * (N + PRF.cost fImpl)^12 ∧
      MAC.Correct pM impl ∧
      (PRF.WellFormed pF fImpl →
        PRF.Secure pF fImpl →
        2 ^ (2 * secBits + 4) * (CWR.Tape.polyFactor 1 *
          (CWR.Tape.inputSize pM { pF with secBits := 0 } (2 * K) eps + 1) ^ 86 *
          (N + 1) ^ 6) ≤ 2 ^ secBits' →
        2 ^ (secBits + 2) * (2 * ℓ + 3) ≤ 2 ^ K →
        secBits + 2 ≤ K → 2 * secBits + 1 ≤ inLen →
        MAC.Secure pM impl) := by
  sorry
