import Definitions.Def_Foundations_Impl_Okamoto_Commit

open SigabaNeo Foundations

theorem solution :
    ∃ K : ℕ, ∀ (P : DLog.ZpParams) (hv : P.Valid) (h : ZMod P.q) (p : SigmaProtocol.Params) (t : ℕ),
      ∃ M : Machine, M.cost ≤ K * (P.width+t+p.secBits+p.chalLen+1)^4 ∧
        ∀ x y, M.run (encodeTuple [SigmaProtocol.paramsWord (Okamoto.rel P hv h) p,
          (Okamoto.model P hv h).xword x, (Okamoto.model P hv h).yword y]) =
          (Okamoto.drawPair P.q t).map fun a =>
            encodeTuple [(Okamoto.model P hv h).vword ((Okamoto.model P hv h).linear y a), (Okamoto.model P hv h).xword a] := by
  refine ⟨8018 * 120^4 + 1038 * 3^42 * 71000^2, ?_⟩
  intro P hv h p t
  refine ⟨Okamoto.Commit.machine P t (P.elt h.val), ?_, fun x y => ?_⟩
  · apply (Okamoto.Commit.cost_bound t hv _ (ElGamalM.ElG.length_elt _)).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
  · exact Okamoto.Commit.run_commit t hv h _
