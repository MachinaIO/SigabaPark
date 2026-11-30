import Definitions.Def_Foundations_Impl_CarterWegmanPoly
import Theorems.Thm_Foundations_CarterWegman_secure_full_poly

open SigabaNeo Foundations

theorem solution (secBits secBits' K ℓ keyLen inLen : ℕ)
    (hp : (2 ^ K - 1).Prime) :
    ∃ C R d : ℕ, ∀ fImpl : Impl PRF.sig, ∃ impl : Impl MAC.sig,
      CarterWegman.IsCWImpl (CarterWegmanPoly.macParams secBits K ℓ keyLen)
        (CarterWegmanPoly.z2Params K ℓ) (CarterWegmanPoly.prfParams secBits' keyLen inLen K)
        (CarterWegmanPoly.dufImpl (CarterWegmanPoly.z2Params K ℓ) (ℓ * (K - 1))) fImpl impl ∧
      MAC.cost impl ≤
        C * (CarterWegmanPoly.dufN (CarterWegmanPoly.z2Params K ℓ) (ℓ * (K - 1)) + PRF.cost fImpl) ^ d ∧
      MAC.Correct (CarterWegmanPoly.macParams secBits K ℓ keyLen) impl ∧
      (PRF.WellFormed (CarterWegmanPoly.prfParams secBits' keyLen inLen K) fImpl →
        PRF.Secure (CarterWegmanPoly.prfParams secBits' keyLen inLen K) fImpl →
        2 ^ (2 * secBits + 4) * R ≤ 2 ^ secBits' → 2 ^ (secBits + 2) * (2 * ℓ + 3) ≤ 2 ^ K →
        secBits + 2 ≤ K → 2 * secBits + 1 ≤ inLen →
        MAC.Secure (CarterWegmanPoly.macParams secBits K ℓ keyLen) impl) := by
  have : Fact (2 ^ K - 1).Prime := ⟨hp⟩
  have hK := PolyUHF.two_le_of_prime hp
  obtain ⟨C, R, d, e, hfull⟩ := CarterWegman.secure_full_poly
    (CarterWegmanPoly.macParams secBits K ℓ keyLen) (CarterWegmanPoly.prfParams secBits' keyLen inLen K)
    (2 * K) ((2 * (ℓ : ℚ) + 3) / 2 ^ K)
  set N := CarterWegmanPoly.dufN (CarterWegmanPoly.z2Params K ℓ) (ℓ * (K - 1))
  refine ⟨C, R * (N + 1) ^ e, d, fun fImpl => ?_⟩
  obtain ⟨impl, h, hc, hcorr, hsec⟩ :=
    hfull (CarterWegmanPoly.dufImpl (CarterWegmanPoly.z2Params K ℓ) (ℓ * (K - 1))) fImpl
  rw [CarterWegmanPoly.cost_dufImpl] at hc hsec
  refine ⟨impl, h, hc, hcorr, fun hWF hSec hC hε hm hn => hsec rfl hWF hSec ?_ (by positivity) hC ?_ hm hn⟩
  · exact CarterWegmanPoly.epsDUF_z2 hK ℓ _ _ _ rfl rfl rfl _
      fun k m hk hm => CarterWegmanPoly.hash_dufImpl K ℓ hK _ rfl k m hk hm
  · have hpos : (0 : ℚ) < 2 ^ K := by positivity
    have : ((2 ^ (secBits + 2) * (2 * ℓ + 3) : ℕ) : ℚ) ≤ ((2 ^ K : ℕ) : ℚ) := by exact_mod_cast hε
    push_cast at this
    show (2 : ℚ) ^ (secBits + 2) * ((2 * (ℓ : ℚ) + 3) / 2 ^ K) ≤ 1
    rw [mul_div_assoc', div_le_one hpos]
    exact this
