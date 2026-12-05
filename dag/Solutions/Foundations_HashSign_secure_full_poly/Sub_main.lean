import Definitions.Def_Foundations_Impl_HashSign
import Theorems.Thm_Foundations_HashSign_impl_exists_poly
import Theorems.Thm_Foundations_HashSign_sReduction_exists_poly
import Theorems.Thm_Foundations_HashSign_hReduction_exists_poly

open SigabaNeo Foundations

open SigabaNeo Foundations

theorem Foundations.HashSign.secure_full_poly (secBits : ℕ) (pS : Signature.Params)
    (pH : CRHash.Params) :
    ∃ K R d : ℕ, ∀ (s : Impl Signature.sig) (hI : Impl CRHash.sig), ∃ impl : Impl Signature.sig,
      HashSign.IsHashSignImpl secBits pS pH s hI impl ∧
      Signature.cost impl ≤ K * (Signature.cost s + CRHash.cost hI) ^ d ∧
      (CRHash.WellDefined pH hI → HashSign.DigestIsMsg pS pH → Signature.Correct pS s →
        Signature.Correct (HashSign.params secBits pH) impl) ∧
      (CRHash.WellDefined pH hI → HashSign.DigestIsMsg pS pH →
        Signature.Secure pS s → CRHash.CollisionResistant pH hI →
        2 ^ (secBits + 1) * (R * (Signature.cost s + CRHash.cost hI) ^ d) ≤ 2 ^ pS.secBits →
        2 ^ (secBits + 1) * (R * (Signature.cost s + CRHash.cost hI) ^ d) ≤ 2 ^ pH.secBits →
        Signature.Secure (HashSign.params secBits pH) impl) := by
  obtain ⟨K, d, hK⟩ := HashSign.impl_exists_poly secBits pS pH
  obtain ⟨K₁, d₁, h₁⟩ := HashSign.sReduction_exists_poly secBits pS pH
  obtain ⟨K₂, d₂, h₂⟩ := HashSign.hReduction_exists_poly secBits pS pH
  refine ⟨K, K₁ + K₂, d + d₁ + d₂, fun s hI => ?_⟩
  obtain ⟨impl, h, hc⟩ := hK s hI
  set c := Signature.cost s + CRHash.cost hI with hcdef
  have hc1 : 1 ≤ c := by
    have := (s.machine Signature.Alg.keyGen).one_le_cost
    rw [hcdef]; unfold Signature.cost; unfold Machine.cost at this; omega
  have hd : c ^ d ≤ c ^ (d + d₁ + d₂) := Nat.pow_le_pow_right hc1 (by omega)
  have hmono : ∀ K' d' x : ℕ, K' ≤ K₁ + K₂ → d' ≤ d + d₁ + d₂ →
      K' * c ^ d' * x ≤ (K₁ + K₂) * c ^ (d + d₁ + d₂) * x := fun K' d' x hK' hd' =>
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hK' (Nat.pow_le_pow_right hc1 hd'))
  refine ⟨impl, h, hc.trans (Nat.mul_le_mul_left _ hd), fun hwd hdm hC =>
      HashSign.correct_of_isHashSignImpl h hwd hdm hC, fun hwd hdm hS hH hRS hRH => ?_⟩
  refine HashSign.secure_of_reductions h hwd hdm hS hH _ _ hRS hRH fun A => ?_
  obtain ⟨BS, hBS, hcS⟩ := h₁ s hI A
  obtain ⟨BH, hBH, hcH⟩ := h₂ s hI A
  exact ⟨BS, BH, hBS, hBH, hcS.trans (hmono K₁ d₁ _ (Nat.le_add_right _ _) (by omega)),
    hcH.trans (hmono K₂ d₂ _ (Nat.le_add_left _ _) (by omega))⟩
