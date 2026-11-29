import Definitions.Def_Foundations_Impl_RSA

open SigabaNeo Foundations

theorem Foundations.RSATDF.tdf_spec :
    ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T k : ℕ)
      (h : (RSA.primePairs rp.primeBits rp.e).Nonempty), RSA.Admissible rp →
      (2 : ℝ) ^ tp.secBits * (RSATDF.reformatFactor tp rp + 2 ^ k * RSATDF.rsaFail rp T) ≤ 2 ^ k →
      ∃ u : Submission (Foundations.TDF tp) RSATDF.rsaRegistry,
        u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [RSATDF.rsaPremise rp k] ∧
        u.N ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1) ^ d ∧
        Spec (Foundations.TDF tp) RSATDF.rsaRegistry u := by
  sorry
