import Definitions.Def_Foundations_Impl_CarterWegmanPoly

open SigabaNeo Foundations

theorem solution
    (secBits secBits' K ℓ keyLen inLen : ℕ) (hp : (2 ^ K - 1).Prime)
    (fImpl : Impl PRF.sig) (impl : Impl MAC.sig)
    (h : CarterWegman.IsCWImpl (CarterWegmanPoly.macParams secBits K ℓ keyLen)
      (CarterWegmanPoly.z2Params K ℓ) (CarterWegmanPoly.prfParams secBits' keyLen inLen K)
      (CarterWegmanPoly.dufImpl (CarterWegmanPoly.z2Params K ℓ) (ℓ * (K - 1))) fImpl impl)
    (hWF : PRF.WellFormed (CarterWegmanPoly.prfParams secBits' keyLen inLen K) fImpl)
    (hSec : PRF.Secure (CarterWegmanPoly.prfParams secBits' keyLen inLen K) fImpl) (C : ℕ)
    (hC : 2 ^ (2 * secBits + 4) * C ≤ 2 ^ secBits')
    (hε : 2 ^ (secBits + 2) * (2 * ℓ + 3) ≤ 2 ^ K) (hm : secBits + 2 ≤ K)
    (hn : 2 * secBits + 1 ≤ inLen)
    (hred : ∀ A : Machine 1, ∃ B : Machine 1,
      CarterWegman.ReductionLaw (CarterWegmanPoly.macParams secBits K ℓ keyLen)
        (CarterWegmanPoly.z2Params K ℓ) (CarterWegmanPoly.prfParams secBits' keyLen inLen K)
        (CarterWegmanPoly.dufImpl (CarterWegmanPoly.z2Params K ℓ) (ℓ * (K - 1))) A B ∧
        B.cost ≤ C * A.cost) :
    MAC.Secure (CarterWegmanPoly.macParams secBits K ℓ keyLen) impl := by
  exact CarterWegmanPoly.secure_poly secBits secBits' K ℓ keyLen inLen hp fImpl impl h hWF hSec C hC hε
    hm hn hred
