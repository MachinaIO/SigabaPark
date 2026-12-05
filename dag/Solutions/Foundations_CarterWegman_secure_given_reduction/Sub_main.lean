import Definitions.Def_Foundations_Impl_CarterWegmanPoly

open SigabaNeo Foundations

theorem solution (pM : MAC.Params) (pF : PRF.Params)
    (hashKeyLen : ℕ) (eps : ℚ) (hImpl : Impl UHF.sig) (fImpl : Impl PRF.sig) (impl : Impl MAC.sig)
    (h : CarterWegman.IsCWImpl pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF hImpl fImpl impl)
    (hkey : pM.keyLen = hashKeyLen + pF.keyLen) (hWF : PRF.WellFormed pF fImpl)
    (hDUF : UHF.EpsDUF (CarterWegman.dufParams pM pF hashKeyLen eps) hImpl) (heps : 0 ≤ eps)
    (hSec : PRF.Secure pF fImpl) (C : ℕ)
    (hC : 2 ^ (2 * pM.secBits + 4) * C ≤ 2 ^ pF.secBits)
    (hε : 2 ^ (pM.secBits + 2) * eps ≤ 1) (hm : pM.secBits + 2 ≤ pF.outLen)
    (hn : 2 * pM.secBits + 1 ≤ pF.inLen)
    (hred : ∀ A : Machine 1, ∃ B : Machine 1,
      CarterWegman.ReductionLaw pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF hImpl A B ∧
        B.cost ≤ C * A.cost) :
    MAC.Secure pM impl := by
  exact CarterWegmanPoly.secure_of_reduction' h hkey hWF hDUF heps hSec C hC hε hm hn hred
