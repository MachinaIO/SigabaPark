import Definitions.Def_Foundations_SigChallengeIDPacketDispatch
import Definitions.Def_Foundations_SigChallengeIDFinishPrimitive

/-! # Primitive call arguments recovered by complete packet dispatch -/
namespace Foundations.SigChallengeIDDispatchSemantics
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDPacketDispatch (result)
open SigChallengeIDVerifierJournal (row)
open SigChallengeIDRespondPrimitive (slot eligible retired)
open SigChallengeIDFinishPrimitive (entry)

theorem response (weak : Bool) (n : ℕ) (q : W) (s : ID.GameState) :
    let out := result false s.impersonating q s.verifiers s.provers
    (if out.token=[true] ∧ out.payload.length=n then some out.payload else none) =
      eligible (SigChallengeIDVerifierOpenPort.active weak) n q s ∧
    out.provers = (if s.impersonating then s.provers else
      (slot q s).elim s.provers (fun x => (retired s x.1).provers)) := by
  have hp : (SigChallengeIDVerifierOpenPort.active weak).probeProver=true := by cases weak <;> rfl
  unfold eligible slot result
  simp only [hp,Bool.true_and]
  cases e : decodeArgs 2 q with
  | none => cases s.impersonating <;> simp
  | some xs =>
    obtain ⟨i,c,rfl⟩ := List.length_eq_two.mp (EtM.decodeArgs_some e).1
    cases s.impersonating <;> simp [SigChallengeIDSlotInvariant.transition,retired,bind,Option.bind]
    cases ei : ID.decodeIndex i with
    | none => simp
    | some j =>
      cases eg : s.provers.getD j none with
      | none => simp at eg;simp [eg]
      | some w => simp at eg;simp [eg]

theorem finish (q : W) (s : ID.GameState) :
    let out := result true s.impersonating q s.verifiers s.provers
    match entry q s with
    | none => out.token=[] ∧ out.rows=s.verifiers
    | some (i,c,b,z) => out.token=row (some (c,b)) ∧ out.payload=z ∧ out.rows=s.verifiers.set i none := by
  unfold entry result
  cases e : decodeArgs 2 q with
  | none => simp
  | some xs =>
    obtain ⟨idx,z,rfl⟩ := List.length_eq_two.mp (EtM.decodeArgs_some e).1
    simp [SigChallengeIDVerifierRetirePort.transition,bind,Option.bind]
    cases ei : ID.decodeIndex idx with
    | none => simp
    | some j =>
      cases eg : s.verifiers.getD j none with
      | none => simp at eg;simp [eg]
      | some v => rcases v with ⟨c,b⟩;simp at eg;simp [eg]

end Foundations.SigChallengeIDDispatchSemantics
