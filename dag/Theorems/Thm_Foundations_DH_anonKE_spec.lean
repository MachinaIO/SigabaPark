import Definitions.Def_Foundations_Impl_DH

open SigabaNeo Foundations

theorem Foundations.DH.anonKE_spec :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : KeyExchange.Params) (t k : ℕ), P.Valid → 1 ≤ p.corrBits →
      (2 : ℝ) ^ p.secBits * ((1 + (P.q : ℝ) / 2 ^ t) ^ 2 * DH.reformatFactor P p) ≤ 2 ^ k →
      ∃ u : Submission (AnonKeyExchange p) DH.cdhRegistry,
        u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [DH.cdhPremise P k] ∧
        u.N ≤ C * (P.width + t + p.secBits + p.corrBits + 1) ^ d ∧
        Spec (AnonKeyExchange p) DH.cdhRegistry u := by
  sorry
