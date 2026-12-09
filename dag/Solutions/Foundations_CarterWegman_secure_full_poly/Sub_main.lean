import Definitions.Def_Foundations_Impl_CarterWegmanPoly
import Theorems.Thm_Foundations_CarterWegman_impl_exists_poly
import Theorems.Thm_Foundations_CarterWegman_reduction_exists_poly

open SigabaNeo Foundations

theorem solution (pM : MAC.Params) (pF : PRF.Params)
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
  obtain ⟨C, d, himpl⟩ := CarterWegman.impl_exists_poly pM pF hashKeyLen eps
  obtain ⟨R, e, hred⟩ := CarterWegman.reduction_exists_poly pM pF hashKeyLen eps
  refine ⟨C, R, d, e, fun hImpl fImpl => ?_⟩
  obtain ⟨impl, h, hc⟩ := himpl hImpl fImpl
  refine ⟨impl, h, hc, CarterWegman.correct_of_isCWImpl h (CarterWegmanPoly.eval_pure pF fImpl)
    (CarterWegmanPoly.hashDet _ hImpl), ?_⟩
  intro hkey hWF hSec hDUF heps hC hε hm hn
  exact CarterWegmanPoly.secure_of_reduction' h hkey hWF hDUF heps hSec
    (R * (UHF.cost hImpl + 1) ^ e) hC hε hm hn (fun A => hred hImpl A)
