import Definitions.Def_Foundations_SigChallengeIDFinishPrimitive

/-! # Response journals over the complete active execution
The guarded prover request has the same message and logging predicate as
the instrumented identification game, including malformed requests.
The public finish computation retains the first accepted attempt.
-/
namespace Foundations.SigChallengeIDResponseJournal
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDRespondPrimitive (slot eligible record History)
open SigChallengeIDFinishPrimitive (Saved)
abbrev Core := ID.GameState × Saved × History

theorem eligibility (atk : ID.Attack) (n : ℕ) (req : W) (s : ID.GameState) :
    eligible atk n req s = if SigChallengeIDSigningHistory.signing atk n 2 req s then
      some (MACChallengeIDTrace.second req) else none := by
  unfold eligible SigChallengeIDSigningHistory.signing
  by_cases cond : atk.probeProver && !s.impersonating
  · have parts := Bool.and_eq_true_iff.mp cond
    simp only [cond,ite_true,parts.1,parts.2,and_self,true_and]
    unfold slot
    cases eq : decodeArgs 2 req with
    | none => rfl
    | some xs =>
      rcases xs with _|⟨idx,_|⟨c,_|⟨z,zs⟩⟩⟩ <;> try rfl
      have e := (EtM.decodeArgs_some eq).2
      have second : MACChallengeIDTrace.second req=c := e ▸ MACChallengeIDTrace.second_pair idx c
      cases hi : ID.decodeIndex idx with
      | none => simp [hi]
      | some i =>
        cases hx : s.provers.getD i none <;> by_cases len : c.length=n <;>
          simp only [hi,hx,len,second,bind,Option.bind,Option.any,Option.isSome,Bool.false_and,Bool.true_and,
            decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true,pure] <;> rfl
  · have g : ¬(atk.probeProver=true ∧ (!s.impersonating)=true) := fun h => cond (Bool.and_eq_true_iff.mpr h)
    simp [cond,Bool.and_eq_true_iff] at g ⊢ <;> tauto

noncomputable def reference (atk : ID.Attack) (n : ℕ) (sig : W → PMF W) (dec : W → W → PMF W)
    (q : Fin 6 × W) (s : Core) : PMF (W × Core) :=
  (SigChallengeIDSession.handler atk n sig dec q s.1).map (fun r =>
    (r.1,r.2,if !s.1.won && r.2.won then SigChallengeIDExtraction.pending q.2 s.1 else s.2.1,
      if SigChallengeIDSigningHistory.signing atk n q.1 q.2 s.1 then s.2.2++[(MACChallengeIDTrace.second q.2,r.1)] else s.2.2))

def erase (s : SigChallengeIDSigningHistory.Journal) : Core := (s.1.1.game,s.1.2,s.2)

theorem projected (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack) (n : ℕ) (vk sk : W)
    (sig : W → PMF W) (dec : W → W → PMF W) (q : Fin atk.channels.length × W) (s : SigChallengeIDSigningHistory.Journal)
    (step : ID.oracle p I atk vk sk (atk.channels.get q.1,q.2) s.1.1.game=
      SigChallengeIDSession.handler atk n sig dec (atk.channels.get q.1,q.2) s.1.1.game) :
    reference atk n sig dec (atk.channels.get q.1,q.2) (erase s) =
      (SigChallengeIDSigningHistory.handler p I n atk vk sk q s).map (fun x => (x.1,erase x.2)) := by
  simp only [SigChallengeIDSigningHistory.handler,SigChallengeIDExtraction.oracle,MACChallengeIDTrace.handle,
    SigChallengeIDExtraction.capture,reference,erase,MACChallengeIDTrace.record,step,PMF.map_comp,Function.comp_def] <;> rfl

theorem other (atk : ID.Attack) (n : ℕ) (sig : W → PMF W) (dec : W → W → PMF W) (q : Fin 6 × W)
    (s : Core) (hp : q.1≠2) (hv : q.1≠5) :
    reference atk n sig dec q s =
      (SigChallengeIDSession.handler atk n (fun _ => PMF.pure []) (fun _ _ => PMF.pure []) q s.1).map
        (fun r => (r.1,r.2,s.2)) := by
  obtain ⟨i,req⟩ := q
  fin_cases i <;> simp_all (config:={decide:=true}) [reference,SigChallengeIDSession.handler,
    SigChallengeIDSigningHistory.signing,PMF.map_comp,Function.comp_def]
  all_goals repeat' split
  all_goals simp [PMF.map_comp,Function.comp_def]

end Foundations.SigChallengeIDResponseJournal
