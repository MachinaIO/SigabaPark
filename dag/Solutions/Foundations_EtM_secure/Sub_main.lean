import Definitions.Def_Foundations_Impl_EtM
import Theorems.Thm_Foundations_EtM_impl_exists

open SigabaNeo Foundations

theorem solution (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) :
    ∃ K : ℕ, ∀ (e : Impl Cipher.sig) (mac : Impl MAC.sig), ∃ impl : Impl AE.sig,
      EtM.IsEtMImpl secBits pE pM e mac impl ∧
      AE.cost impl ≤ K * (Cipher.cost e + MAC.cost mac) ^ 3 ∧
      (Cipher.Correct pE e → MAC.Correct pM mac → EtM.CtIsMsg pE pM e →
        AE.Correct (EtM.params secBits pE pM) impl) ∧
      (∀ R : ℕ, (∀ A : Machine 1, ∃ B : Machine 1,
          EtM.CPAReductionLaw secBits pE pM e mac A B ∧ B.cost ≤ R * A.cost) →
        CPACipher.CPASecure pE e → 2 ^ secBits * R ≤ 2 ^ pE.secBits →
        AE.CPASecure (EtM.params secBits pE pM) impl) ∧
      (∀ R : ℕ, (∀ A : Machine 1, ∃ B : Machine 1,
          EtM.CIReductionLaw secBits pE pM e mac A B ∧ B.cost ≤ R * A.cost) →
        MAC.Secure pM mac → EtM.CtIsMsg pE pM e → 2 ^ secBits * R ≤ 2 ^ pM.secBits →
        AE.CISecure (EtM.params secBits pE pM) impl) := by
  obtain ⟨K, hK⟩ := EtM.impl_exists secBits pE pM
  refine ⟨K, fun e mac => ?_⟩
  obtain ⟨impl, h, hc⟩ := hK e mac
  exact ⟨impl, h, hc, fun hEc hMc hct => EtM.correct_of_isEtMImpl h hct hEc hMc,
    fun R hred hE hR => EtM.cpaSecure_of_reduction h hE R hR hred,
    fun R hred hM hct hR => EtM.ciSecure_of_reduction h hct hM R hR hred⟩
