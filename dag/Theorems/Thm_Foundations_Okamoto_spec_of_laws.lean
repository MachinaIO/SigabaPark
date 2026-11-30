import Definitions.Def_Foundations_Impl_Okamoto

open SigabaNeo Foundations

theorem Foundations.Okamoto.spec_of_laws (P : DLog.ZpParams) (hv : P.Valid) (h : ZMod P.q) (p : SigmaProtocol.Params)
    (t : ℕ) (R : Registry) (I : Impl SigmaProtocol.sig) (hc : 2^p.chalLen ≤ P.q)
    (ht : (P.q + P.q) * 2^p.secBits ≤ 2^t) (hl : Okamoto.ProtocolLaws P hv h p t I) :
    ∃ u : Submission (SigmaProtocolStat (Okamoto.rel P hv h) p) R,
      u.impl = I ∧ (∀ i, u.deps i = []) ∧ u.N = SigmaProtocol.cost I ∧ Spec (SigmaProtocolStat (Okamoto.rel P hv h) p) R u := by
  sorry
