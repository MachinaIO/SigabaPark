import Definitions.Def_Foundations_Impl_EtM
import Theorems.Thm_Foundations_EtM_impl_exists_poly
import Theorems.Thm_Foundations_EtM_cpaReduction_exists
import Theorems.Thm_Foundations_EtM_ciReduction_exists

open SigabaNeo Foundations

theorem solution (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) :
    ∃ K R d : ℕ, ∀ (e : Impl Cipher.sig) (mac : Impl MAC.sig), ∃ impl : Impl AE.sig,
      EtM.IsEtMImpl secBits pE pM e mac impl ∧
      AE.cost impl ≤ K * (Cipher.cost e + MAC.cost mac) ^ d ∧
      (Cipher.Correct pE e → MAC.Correct pM mac → EtM.CtIsMsg pE pM e →
        AE.Correct (EtM.params secBits pE pM) impl) ∧
      (CPACipher.CPASecure pE e →
        2 ^ secBits * (R * (Cipher.cost e + MAC.cost mac) ^ d) ≤ 2 ^ pE.secBits →
        AE.CPASecure (EtM.params secBits pE pM) impl) ∧
      (MAC.Secure pM mac → EtM.CtIsMsg pE pM e →
        2 ^ secBits * (R * (Cipher.cost e + MAC.cost mac) ^ d) ≤ 2 ^ pM.secBits →
        AE.CISecure (EtM.params secBits pE pM) impl) := by
  obtain ⟨K, d, hK⟩ := EtM.impl_exists_poly secBits pE pM
  obtain ⟨K₁, h₁⟩ := EtM.cpaReduction_exists secBits pE pM
  obtain ⟨K₂, h₂⟩ := EtM.ciReduction_exists secBits pE pM
  refine ⟨K, K₁ + K₂, d + 3, fun e mac => ?_⟩
  obtain ⟨impl, h, hc⟩ := hK e mac
  set c := Cipher.cost e + MAC.cost mac with hcdef
  have hc1 : 1 ≤ c := by
    have := (e.machine Cipher.Alg.enc).one_le_cost
    rw [hcdef]; unfold Cipher.cost; unfold Machine.cost at this; omega
  have hd : c ^ d ≤ c ^ (d + 3) := Nat.pow_le_pow_right hc1 (by omega)
  have h3 : c ^ 3 ≤ c ^ (d + 3) := Nat.pow_le_pow_right hc1 (by omega)
  have hred : ∀ (K' : ℕ) (P : Machine 1 → Machine 1 → Prop), K' ≤ K₁ + K₂ →
      (∀ A : Machine 1, ∃ B : Machine 1, P A B ∧ B.cost ≤ K' * c ^ 3 * A.cost) →
      ∀ A : Machine 1, ∃ B : Machine 1, P A B ∧ B.cost ≤ (K₁ + K₂) * c ^ (d + 3) * A.cost := by
    intro K' P hK' hP A
    obtain ⟨B, hB, hBc⟩ := hP A
    exact ⟨B, hB, hBc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hK' h3))⟩
  refine ⟨impl, h, hc.trans (Nat.mul_le_mul_left _ hd), fun hEc hMc hct =>
      EtM.correct_of_isEtMImpl h hct hEc hMc, fun hE hR => ?_, fun hM hct hR => ?_⟩
  · refine EtM.cpaSecure_of_reduction h hE ((K₁ + K₂) * c ^ (d + 3)) hR ?_
    exact hred K₁ _ (Nat.le_add_right _ _) (h₁ e mac)
  · refine EtM.ciSecure_of_reduction h hct hM ((K₁ + K₂) * c ^ (d + 3)) hR ?_
    exact hred K₂ _ (Nat.le_add_left _ _) (h₂ e mac)
