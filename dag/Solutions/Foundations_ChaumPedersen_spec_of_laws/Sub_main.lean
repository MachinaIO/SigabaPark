import Definitions.Def_Foundations_Impl_ChaumPedersen

open SigabaNeo Foundations

theorem solution (P : DLog.ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params)
    (t : ℕ) (R : Registry) (I : Impl SigmaProtocol.sig) (hc : 2^p.chalLen ≤ P.q)
    (ht : P.q * 2^p.secBits ≤ 2^t) (hl : ChaumPedersen.ProtocolLaws P hv p t I) :
    ∃ u : Submission (SigmaProtocolStat (ChaumPedersen.rel P hv) p) R,
      u.impl = I ∧ (∀ i, u.deps i = []) ∧ u.N = SigmaProtocol.cost I ∧ Spec (SigmaProtocolStat (ChaumPedersen.rel P hv) p) R u := by
  obtain ⟨h₁,h₂,h₃⟩ := ChaumPedersen.properties P hv p t I hc ht hl
  let u : Submission (SigmaProtocolStat (ChaumPedersen.rel P hv) p) R :=
    { impl := I, deps := fun _ => [], N := SigmaProtocol.cost I }
  refine ⟨u, rfl, fun _ => rfl, rfl, fun (i : Fin 3) _ => ?_, le_rfl⟩
  change (if i = 0 then SigmaProtocol.Correct _ _ _ else if i = 1 then SigmaProtocol.SpecialSound _ _ _
    else SigmaProtocol.SpecialSHVZK _ _ _)
  split_ifs <;> assumption
