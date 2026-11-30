import Definitions.Def_Foundations_Impl_ChaumPedersen_Machines

open SigabaNeo Foundations

theorem solution :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ),
      2^p.chalLen ≤ P.q → ∃ I : Impl SigmaProtocol.sig,
        ChaumPedersen.ProtocolLaws P hv p t I ∧ SigmaProtocol.cost I ≤ C * (P.width + t + p.secBits + p.chalLen + 1)^d := by
  refine ⟨ChaumPedersen.costC, 4, ?_⟩
  intro P hv p t hc
  exact ⟨ChaumPedersen.implementation P p t, ChaumPedersen.laws P p t hv hc, ChaumPedersen.cost_bound P p t hv⟩
