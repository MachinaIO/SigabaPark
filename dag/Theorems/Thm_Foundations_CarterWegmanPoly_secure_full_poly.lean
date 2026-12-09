import Definitions.Def_Foundations_Impl_CarterWegmanPoly

open SigabaNeo Foundations

theorem Foundations.CarterWegmanPoly.secure_full_poly (secBits secBits' K ℓ keyLen inLen : ℕ)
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
  sorry
