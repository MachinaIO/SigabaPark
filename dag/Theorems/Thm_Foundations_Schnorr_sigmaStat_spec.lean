import Definitions.Def_Foundations_Impl_Schnorr

open SigabaNeo Foundations

theorem Foundations.Schnorr.sigmaStat_spec :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : SigmaProtocol.Params) (t : ℕ) (R : Registry), P.Valid →
      2 ^ p.chalLen ≤ P.q → P.q * 2 ^ p.secBits ≤ 2 ^ t →
      ∃ u : Submission (SigmaProtocolStat (Schnorr.rel P) p) R,
        (∀ i, u.deps i = []) ∧
        u.N ≤ C * (P.width + t + p.secBits + p.chalLen + 1) ^ d ∧
        Spec (SigmaProtocolStat (Schnorr.rel P) p) R u := by
  sorry
