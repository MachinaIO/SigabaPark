import Definitions.Def_Foundations_HashSign_PowRed
import Theorems.Thm_Foundations_HashSign_impl_exists_poly
import Theorems.Thm_Foundations_HashSign_sReduction_exists_polyE
import Theorems.Thm_Foundations_HashSign_hReduction_exists_polyE

open SigabaNeo Foundations

theorem solution (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) :
    ∃ K R d e : ℕ, ∀ (s : Impl Signature.sig) (hI : Impl CRHash.sig), ∃ impl : Impl Signature.sig,
      HashSign.IsHashSignImpl secBits pS pH s hI impl ∧
      Signature.cost impl ≤ K * (Signature.cost s + CRHash.cost hI) ^ d ∧
      (CRHash.WellDefined pH hI → HashSign.DigestIsMsg pS pH → Signature.Correct pS s →
        Signature.Correct (HashSign.params secBits pH) impl) ∧
      (CRHash.WellDefined pH hI → HashSign.DigestIsMsg pS pH →
        Signature.Secure pS s → CRHash.CollisionResistant pH hI →
        2 ^ (e * secBits + 1) * (R * (Signature.cost s + CRHash.cost hI) ^ d) ≤ 2 ^ pS.secBits →
        2 ^ (e * secBits + 1) * (R * (Signature.cost s + CRHash.cost hI) ^ d) ≤ 2 ^ pH.secBits →
        Signature.Secure (HashSign.params secBits pH) impl) := by
  obtain ⟨K, d, hK⟩ := HashSign.impl_exists_poly secBits pS pH
  obtain ⟨K₁, d₁, e₁, h₁⟩ := HashSign.sReduction_exists_polyE secBits pS pH
  obtain ⟨K₂, d₂, e₂, h₂⟩ := HashSign.hReduction_exists_polyE secBits pS pH
  refine ⟨K, K₁ + K₂, d + d₁ + d₂, e₁ + e₂ + 1, fun s hI => ?_⟩
  obtain ⟨impl, h, hc⟩ := hK s hI
  set c := Signature.cost s + CRHash.cost hI with hcdef
  have hc1 : 1 ≤ c := by
    have := (s.machine Signature.Alg.keyGen).one_le_cost
    rw [hcdef]; unfold Signature.cost; unfold Machine.cost at this; omega
  have hd : c ^ d ≤ c ^ (d + d₁ + d₂) := Nat.pow_le_pow_right hc1 (by omega)
  have hmono : ∀ (A : Machine 1) (K' d' e' : ℕ), K' ≤ K₁ + K₂ → d' ≤ d + d₁ + d₂ →
      e' ≤ e₁ + e₂ + 1 →
      K' * c ^ d' * A.cost ^ e' ≤ (K₁ + K₂) * c ^ (d + d₁ + d₂) * A.cost ^ (e₁ + e₂ + 1) :=
    fun A K' d' e' hK' hd' he' => Nat.mul_le_mul (Nat.mul_le_mul hK' (Nat.pow_le_pow_right hc1 hd'))
      (Nat.pow_le_pow_right A.one_le_cost he')
  refine ⟨impl, h, hc.trans (Nat.mul_le_mul_left _ hd), fun hwd hdm hC =>
      HashSign.correct_of_isHashSignImpl h hwd hdm hC, fun hwd hdm hS hH hRS hRH => ?_⟩
  refine HashSign.secure_of_reductions_pow h hwd hdm hS hH _ _ (e₁ + e₂ + 1) (by omega) hRS hRH
    fun A => ?_
  obtain ⟨BS, hBS, hcS⟩ := h₁ s hI A
  obtain ⟨BH, hBH, hcH⟩ := h₂ s hI A
  refine ⟨BS, BH, hBS, hBH, ?_, ?_⟩
  · calc BS.cost ≤ K₁ * c ^ d₁ * A.cost ^ e₁ := hcS
      _ ≤ (K₁ + K₂) * c ^ (d + d₁ + d₂) * A.cost ^ (e₁ + e₂ + 1) :=
        hmono A K₁ d₁ e₁ (Nat.le_add_right _ _) (by omega) (by omega)
      _ = (K₁ + K₂) * c ^ (d + d₁ + d₂) * A.cost ^ (e₁ + e₂ + 1) := rfl
  · exact hcH.trans (hmono A K₂ d₂ e₂ (Nat.le_add_left _ _) (by omega) (by omega))
