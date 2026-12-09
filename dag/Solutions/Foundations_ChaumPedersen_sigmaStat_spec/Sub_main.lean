import Definitions.Def_Foundations_Impl_ChaumPedersen_Machines

open SigabaNeo Foundations

theorem solution :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ) (R : Registry),
      2^p.chalLen ≤ P.q → P.q * 2^p.secBits ≤ 2^t →
      ∃ u : Submission (SigmaProtocolStat (ChaumPedersen.rel P hv) p) R,
        (∀ i, u.deps i = []) ∧ u.N ≤ C * (P.width + t + p.secBits + p.chalLen + 1)^d ∧
        Spec (SigmaProtocolStat (ChaumPedersen.rel P hv) p) R u := by
  refine ⟨ChaumPedersen.costC, 4, ?_⟩
  intro P hv p t R hc ht
  let I := ChaumPedersen.implementation P p t
  let u : Submission (SigmaProtocolStat (ChaumPedersen.rel P hv) p) R :=
    { impl := I, deps := fun _ => [], N := SigmaProtocol.cost I }
  obtain ⟨h₁,h₂,h₃⟩ := ChaumPedersen.properties P hv p t I hc ht (ChaumPedersen.laws P p t hv hc)
  refine ⟨u, fun _ => rfl, ChaumPedersen.cost_bound P p t hv, fun (i : Fin 3) _ => ?_, le_rfl⟩
  change (if i = 0 then SigmaProtocol.Correct _ _ _ else if i = 1 then SigmaProtocol.SpecialSound _ _ _
    else SigmaProtocol.SpecialSHVZK _ _ _)
  split_ifs <;> assumption
