import Definitions.Def_Foundations_Impl_ChaumPedersen

open SigabaNeo Foundations

theorem Foundations.ChaumPedersen.machines_exist :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ),
      2^p.chalLen ≤ P.q → ∃ I : Impl SigmaProtocol.sig,
        ChaumPedersen.ProtocolLaws P hv p t I ∧ SigmaProtocol.cost I ≤ C * (P.width + t + p.secBits + p.chalLen + 1)^d := by
  sorry
