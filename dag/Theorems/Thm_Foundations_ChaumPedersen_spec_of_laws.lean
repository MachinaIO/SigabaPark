import Definitions.Def_Foundations_Impl_ChaumPedersen

open SigabaNeo Foundations

theorem Foundations.ChaumPedersen.spec_of_laws (P : DLog.ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params)
    (t : ℕ) (R : Registry) (I : Impl SigmaProtocol.sig) (hc : 2^p.chalLen ≤ P.q)
    (ht : P.q * 2^p.secBits ≤ 2^t) (hl : ChaumPedersen.ProtocolLaws P hv p t I) :
    ∃ u : Submission (SigmaProtocolStat (ChaumPedersen.rel P hv) p) R,
      u.impl = I ∧ (∀ i, u.deps i = []) ∧ u.N = SigmaProtocol.cost I ∧ Spec (SigmaProtocolStat (ChaumPedersen.rel P hv) p) R u := by
  sorry
