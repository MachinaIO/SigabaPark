import Definitions.Def_Foundations_Impl_CarterWegman

open SigabaNeo Foundations

theorem Foundations.CarterWegman.macAdv_bound (pM : MAC.Params) (pF : PRF.Params)
    (hashKeyLen : ℕ) (eps : ℚ) (hImpl : Impl UHF.sig) (fImpl : Impl PRF.sig) (impl : Impl MAC.sig)
    (h : CarterWegman.IsCWImpl pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF hImpl fImpl impl)
    (hkey : pM.keyLen = hashKeyLen + pF.keyLen) (hWF : PRF.WellFormed pF fImpl)
    (hDUF : UHF.EpsDUF (CarterWegman.dufParams pM pF hashKeyLen eps) hImpl) (heps : 0 ≤ eps)
    (A B : Machine 1)
    (hB : CarterWegman.ReductionLaw pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF hImpl A B) :
    prob (MAC.forgeExp pM impl A) (· = true) ≤
      |outputsOne (PRF.prfExp pF (PRF.realFun pF fImpl) B) -
          outputsOne (PRF.prfExp pF (PRF.idealFun pF) B)| +
        ((A.time.choose 2 : ℝ) / 2 ^ pF.inLen + eps + (1 / 2) ^ pF.outLen) := by
  sorry
