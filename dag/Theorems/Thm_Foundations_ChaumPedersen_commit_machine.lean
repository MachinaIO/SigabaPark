import Definitions.Def_Foundations_Impl_ChaumPedersen_Commit

open SigabaNeo Foundations

theorem Foundations.ChaumPedersen.commit_machine :
    ∃ K : ℕ, ∀ (P : DLog.ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ),
      ∃ M : Machine, M.cost ≤ K * (P.width+t+p.secBits+p.chalLen+1)^4 ∧
        ∀ x y, M.run (encodeTuple [SigmaProtocol.paramsWord (ChaumPedersen.rel P hv) p,
          (ChaumPedersen.model P hv).xword x, (ChaumPedersen.model P hv).yword y]) =
          (LinearSigma.draw P.q t).map fun a =>
            encodeTuple [(ChaumPedersen.model P hv).vword ((ChaumPedersen.model P hv).linear y a), (ChaumPedersen.model P hv).xword a] := by
  sorry
