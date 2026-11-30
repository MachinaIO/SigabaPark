import Definitions.Def_Foundations_Impl_Okamoto_Machines

open SigabaNeo Foundations

theorem solution :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (hv : P.Valid) (h : ZMod P.q) (p : SigmaProtocol.Params) (t : ℕ),
      2^p.chalLen ≤ P.q → ∃ I : Impl SigmaProtocol.sig,
        Okamoto.ProtocolLaws P hv h p t I ∧ SigmaProtocol.cost I ≤ C * (P.width + t + p.secBits + p.chalLen + 1)^d := by
  refine ⟨Okamoto.costC, 4, ?_⟩
  intro P hv h p t hc
  exact ⟨Okamoto.implementation P p t (P.elt h.val), Okamoto.laws P p t hv h hc, Okamoto.cost_bound P p t hv _ (ElGamalM.ElG.length_elt _)⟩
