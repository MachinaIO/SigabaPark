import Definitions.Def_Foundations_Impl_ChaumPedersen_Commit

open SigabaNeo Foundations

theorem solution :
    ∃ K : ℕ, ∀ (P : DLog.ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ),
      ∃ M : Machine, M.cost ≤ K * (P.width+t+p.secBits+p.chalLen+1)^4 ∧
        ∀ x y, M.run (encodeTuple [SigmaProtocol.paramsWord (ChaumPedersen.rel P hv) p,
          (ChaumPedersen.model P hv).xword x, (ChaumPedersen.model P hv).yword y]) =
          (LinearSigma.draw P.q t).map fun a =>
            encodeTuple [(ChaumPedersen.model P hv).vword ((ChaumPedersen.model P hv).linear y a), (ChaumPedersen.model P hv).xword a] := by
  refine ⟨8018 * 250^4 + 1038 * 3^42 * 75000^2, ?_⟩
  intro P hv p t
  exact ⟨ChaumPedersen.Commit.machine P p t, ChaumPedersen.Commit.cost_bound p t hv,
    ChaumPedersen.Commit.run_commit p t hv⟩
