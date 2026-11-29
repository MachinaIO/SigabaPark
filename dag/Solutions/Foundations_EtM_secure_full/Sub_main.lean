import Definitions.Def_Foundations_Impl_EtM
import Theorems.Thm_Foundations_EtM_secure
import Theorems.Thm_Foundations_EtM_cpaReduction_exists
import Theorems.Thm_Foundations_EtM_ciReduction_exists

open SigabaNeo Foundations

theorem solution (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) :
    ∃ K R : ℕ, ∀ (e : Impl Cipher.sig) (mac : Impl MAC.sig), ∃ impl : Impl AE.sig,
      EtM.IsEtMImpl secBits pE pM e mac impl ∧
      AE.cost impl ≤ K * (Cipher.cost e + MAC.cost mac) ^ 3 ∧
      (Cipher.Correct pE e → MAC.Correct pM mac → EtM.CtIsMsg pE pM e →
        AE.Correct (EtM.params secBits pE pM) impl) ∧
      (CPACipher.CPASecure pE e →
        2 ^ secBits * (R * (Cipher.cost e + MAC.cost mac) ^ 3) ≤ 2 ^ pE.secBits →
        AE.CPASecure (EtM.params secBits pE pM) impl) ∧
      (MAC.Secure pM mac → EtM.CtIsMsg pE pM e →
        2 ^ secBits * (R * (Cipher.cost e + MAC.cost mac) ^ 3) ≤ 2 ^ pM.secBits →
        AE.CISecure (EtM.params secBits pE pM) impl) := by
  obtain ⟨K, hK⟩ := EtM.secure secBits pE pM
  obtain ⟨K₁, h₁⟩ := EtM.cpaReduction_exists secBits pE pM
  obtain ⟨K₂, h₂⟩ := EtM.ciReduction_exists secBits pE pM
  refine ⟨K, K₁ + K₂, fun e mac => ?_⟩
  obtain ⟨impl, h, hc, hcor, hcpa, hci⟩ := hK e mac
  refine ⟨impl, h, hc, hcor, fun hE hR => hcpa _ (fun A => ?_) hE hR,
    fun hM hct hR => hci _ (fun A => ?_) hM hct hR⟩
  · obtain ⟨B, hB, hBc⟩ := h₁ e mac A
    exact ⟨B, hB, hBc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_add_right _ _)))⟩
  · obtain ⟨B, hB, hBc⟩ := h₂ e mac A
    exact ⟨B, hB, hBc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_add_left _ _)))⟩
