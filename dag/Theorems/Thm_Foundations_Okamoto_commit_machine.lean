import Definitions.Def_Foundations_Impl_Okamoto_Commit

open SigabaNeo Foundations

theorem Foundations.Okamoto.commit_machine :
    ∃ K : ℕ, ∀ (P : DLog.ZpParams) (hv : P.Valid) (h : ZMod P.q) (p : SigmaProtocol.Params) (t : ℕ),
      ∃ M : Machine, M.cost ≤ K * (P.width+t+p.secBits+p.chalLen+1)^4 ∧
        ∀ x y, M.run (encodeTuple [SigmaProtocol.paramsWord (Okamoto.rel P hv h) p,
          (Okamoto.model P hv h).xword x, (Okamoto.model P hv h).yword y]) =
          (Okamoto.drawPair P.q t).map fun a =>
            encodeTuple [(Okamoto.model P hv h).vword ((Okamoto.model P hv h).linear y a), (Okamoto.model P hv h).xword a] := by
  sorry
