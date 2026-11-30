import Definitions.Def_Foundations_Impl_EtM
import Definitions.Def_Foundations_EtM_Machines
import Definitions.Def_Foundations_EtM_RedCost

open SigabaNeo Foundations

theorem solution (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params)
    (e : Impl Cipher.sig) (mac : Impl MAC.sig) :
    ∃ impl : Impl AE.sig,
      EtM.IsEtMImpl secBits pE pM e mac impl ∧
      AE.cost impl ≤ EtMM.costK secBits pE pM * (Cipher.cost e + MAC.cost mac) ^ 16 ∧
      (Cipher.Correct pE e → MAC.Correct pM mac → EtM.CtIsMsg pE pM e →
        AE.Correct (EtM.params secBits pE pM) impl) ∧
      (CPACipher.CPASecure pE e →
        2 ^ secBits * (EtMR.KCPA secBits pE pM * (Cipher.cost e + MAC.cost mac) ^ 6) ≤
          2 ^ pE.secBits →
        AE.CPASecure (EtM.params secBits pE pM) impl) ∧
      (MAC.Secure pM mac → EtM.CtIsMsg pE pM e →
        2 ^ secBits * (EtMR.KCI secBits pE pM * (Cipher.cost e + MAC.cost mac) ^ 6) ≤
          2 ^ pM.secBits →
        AE.CISecure (EtM.params secBits pE pM) impl) := by
  refine ⟨EtMM.impl secBits pE pM e mac, EtMM.isEtMImpl, EtMM.cost_le,
    fun hEc hMc hct => EtM.correct_of_isEtMImpl EtMM.isEtMImpl hct hEc hMc,
    fun hE hR => ?_, fun hM hct hR => ?_⟩
  · refine EtM.cpaSecure_of_reduction EtMM.isEtMImpl hE _ hR fun A => ?_
    refine ⟨EtMR.machCPA secBits pE pM e mac A, EtMR.cpaReductionLaw_machCPA secBits pE pM e mac A,
      ?_⟩
    have := EtMR.cost_machCPA_le secBits pE pM e mac A
    simpa [mul_assoc] using this
  · refine EtM.ciSecure_of_reduction EtMM.isEtMImpl hct hM _ hR fun A => ?_
    refine ⟨EtMR.machCI secBits pE pM e mac A, EtMR.ciReductionLaw_machCI secBits pE pM e mac A,
      ?_⟩
    have := EtMR.cost_machCI_le secBits pE pM e mac A
    simpa [mul_assoc] using this
