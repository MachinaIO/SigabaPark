import Definitions.Def_Foundations_Impl_ChaumPedersen

open SigabaNeo Foundations

theorem Foundations.ChaumPedersen.sigmaStat_spec :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ) (R : Registry),
      2^p.chalLen ≤ P.q → P.q * 2^p.secBits ≤ 2^t →
      ∃ u : Submission (SigmaProtocolStat (ChaumPedersen.rel P hv) p) R,
        (∀ i, u.deps i = []) ∧ u.N ≤ C * (P.width + t + p.secBits + p.chalLen + 1)^d ∧
        Spec (SigmaProtocolStat (ChaumPedersen.rel P hv) p) R u := by
  sorry
