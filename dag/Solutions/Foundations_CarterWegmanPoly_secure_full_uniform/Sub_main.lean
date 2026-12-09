import Definitions.Def_Foundations_CW_TapeCost

open SigabaNeo Foundations

theorem solution (secBits secBits' K ℓ keyLen inLen : ℕ)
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
  dsimp only
  have : Fact (2 ^ K - 1).Prime := ⟨hp⟩
  have hK := PolyUHF.two_le_of_prime hp
  obtain ⟨impl,h,hc,hcorr,hsec⟩ := CWR.Tape.secure_fixed
    (CarterWegmanPoly.macParams secBits K ℓ keyLen)
    (CarterWegmanPoly.prfParams secBits' keyLen inLen K)
    (2*K) ((2*(ℓ : ℚ)+3)/2^K)
    (CarterWegmanPoly.dufImpl (CarterWegmanPoly.z2Params K ℓ) (ℓ*(K-1))) fImpl
  rw [CarterWegmanPoly.cost_dufImpl] at hc hsec
  refine ⟨impl,h,hc,hcorr,fun hWF hSec hC hε hm hn => hsec rfl hWF hSec ?_ (by positivity) ?_ ?_ hm hn⟩
  · exact CarterWegmanPoly.epsDUF_z2 hK ℓ _ _ _ rfl rfl rfl _
      fun k m hk hm => CarterWegmanPoly.hash_dufImpl K ℓ hK _ rfl k m hk hm
  · apply le_trans _ hC
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_right
    exact (CWR.Tape.KB_le _ _ _ _).trans (CWR.Tape.growth.bound _)
  · have hpos : (0 : ℚ) < 2 ^ K := by positivity
    have : ((2 ^ (secBits + 2) * (2 * ℓ + 3) : ℕ) : ℚ) ≤ ((2 ^ K : ℕ) : ℚ) := by exact_mod_cast hε
    push_cast at this
    show (2 : ℚ) ^ (secBits + 2) * ((2 * (ℓ : ℚ) + 3) / 2 ^ K) ≤ 1
    rw [mul_div_assoc', div_le_one hpos]
    exact this

