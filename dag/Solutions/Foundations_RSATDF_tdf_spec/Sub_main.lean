import Definitions.Def_Foundations_Impl_RSA
import Theorems.Thm_Foundations_RSATDF_machines_exist

open SigabaNeo Foundations

theorem solution :
    ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T k : ℕ)
      (h : (RSA.primePairs rp.primeBits rp.e).Nonempty), RSA.Admissible rp →
      (2 : ℝ) ^ tp.secBits * (RSATDF.reformatFactor tp rp + 2 ^ k * RSATDF.rsaFail rp T) ≤ 2 ^ k →
      ∃ u : Submission (Foundations.TDF tp) RSATDF.rsaRegistry,
        u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [RSATDF.rsaPremise rp k] ∧
        u.N ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1) ^ d ∧
        Spec (Foundations.TDF tp) RSATDF.rsaRegistry u := by
  obtain ⟨C, d, hm⟩ := Foundations.RSATDF.machines_exist
  refine ⟨C, d, fun tp rp T k h hadm hpar => ?_⟩
  obtain ⟨impl, hcorr, hdom, hc⟩ := hm tp rp T h hadm
  have hℓ : 1 ≤ rp.primeBits := by have := hadm.1; omega
  exact ⟨RSATDF.submission tp rp impl _ k, rfl, rfl, le_rfl,
    RSATDF.spec_of_dominated tp rp h impl _ k zero_le_one (RSATDF.rsaFail_nonneg rp hℓ T) hcorr
      hdom hc (by simpa using hpar)⟩
