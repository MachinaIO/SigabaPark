import Definitions.Def_Foundations_Impl_Okamoto

open SigabaNeo Foundations

theorem Foundations.Okamoto.sigmaStat_spec :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (hv : P.Valid) (h : ZMod P.q) (p : SigmaProtocol.Params) (t : ℕ) (R : Registry),
      2^p.chalLen ≤ P.q → (P.q + P.q) * 2^p.secBits ≤ 2^t →
      ∃ u : Submission (SigmaProtocolStat (Okamoto.rel P hv h) p) R,
        (∀ i, u.deps i = []) ∧ u.N ≤ C * (P.width + t + p.secBits + p.chalLen + 1)^d ∧
        Spec (SigmaProtocolStat (Okamoto.rel P hv h) p) R u := by
  sorry
