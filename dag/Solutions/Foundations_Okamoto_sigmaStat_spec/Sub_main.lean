import Definitions.Def_Foundations_Impl_Okamoto_Machines

open SigabaNeo Foundations

theorem solution :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (hv : P.Valid) (h : ZMod P.q) (p : SigmaProtocol.Params) (t : ℕ) (R : Registry),
      2^p.chalLen ≤ P.q → (P.q + P.q) * 2^p.secBits ≤ 2^t →
      ∃ u : Submission (SigmaProtocolStat (Okamoto.rel P hv h) p) R,
        (∀ i, u.deps i = []) ∧ u.N ≤ C * (P.width + t + p.secBits + p.chalLen + 1)^d ∧
        Spec (SigmaProtocolStat (Okamoto.rel P hv h) p) R u := by
  refine ⟨Okamoto.costC, 4, ?_⟩
  intro P hv h p t R hc ht
  let I := Okamoto.implementation P p t (P.elt h.val)
  let u : Submission (SigmaProtocolStat (Okamoto.rel P hv h) p) R :=
    { impl := I, deps := fun _ => [], N := SigmaProtocol.cost I }
  obtain ⟨h₁,h₂,h₃⟩ := Okamoto.properties P hv h p t I hc ht (Okamoto.laws P p t hv h hc)
  refine ⟨u, fun _ => rfl, Okamoto.cost_bound P p t hv _ (ElGamalM.ElG.length_elt _), fun (i : Fin 3) _ => ?_, le_rfl⟩
  change (if i = 0 then SigmaProtocol.Correct _ _ _ else if i = 1 then SigmaProtocol.SpecialSound _ _ _
    else SigmaProtocol.SpecialSHVZK _ _ _)
  split_ifs <;> assumption
