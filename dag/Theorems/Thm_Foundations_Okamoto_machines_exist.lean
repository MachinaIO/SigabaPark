import Definitions.Def_Foundations_Impl_Okamoto

open SigabaNeo Foundations

theorem Foundations.Okamoto.machines_exist :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (hv : P.Valid) (h : ZMod P.q) (p : SigmaProtocol.Params) (t : ℕ),
      2^p.chalLen ≤ P.q → ∃ I : Impl SigmaProtocol.sig,
        Okamoto.ProtocolLaws P hv h p t I ∧ SigmaProtocol.cost I ≤ C * (P.width + t + p.secBits + p.chalLen + 1)^d := by
  sorry
