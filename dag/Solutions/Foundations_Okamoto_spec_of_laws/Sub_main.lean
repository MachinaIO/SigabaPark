import Definitions.Def_Foundations_Impl_Okamoto

open SigabaNeo Foundations

theorem solution (P : DLog.ZpParams) (hv : P.Valid) (h : ZMod P.q) (p : SigmaProtocol.Params)
    (t : ℕ) (R : Registry) (I : Impl SigmaProtocol.sig) (hc : 2^p.chalLen ≤ P.q)
    (ht : (P.q + P.q) * 2^p.secBits ≤ 2^t) (hl : Okamoto.ProtocolLaws P hv h p t I) :
    ∃ u : Submission (SigmaProtocolStat (Okamoto.rel P hv h) p) R,
      u.impl = I ∧ (∀ i, u.deps i = []) ∧ u.N = SigmaProtocol.cost I ∧ Spec (SigmaProtocolStat (Okamoto.rel P hv h) p) R u := by
  obtain ⟨h₁,h₂,h₃⟩ := Okamoto.properties P hv h p t I hc ht hl
  let u : Submission (SigmaProtocolStat (Okamoto.rel P hv h) p) R :=
    { impl := I, deps := fun _ => [], N := SigmaProtocol.cost I }
  refine ⟨u, rfl, fun _ => rfl, rfl, fun (i : Fin 3) _ => ?_, le_rfl⟩
  change (if i = 0 then SigmaProtocol.Correct _ _ _ else if i = 1 then SigmaProtocol.SpecialSound _ _ _
    else SigmaProtocol.SpecialSHVZK _ _ _)
  split_ifs <;> assumption
