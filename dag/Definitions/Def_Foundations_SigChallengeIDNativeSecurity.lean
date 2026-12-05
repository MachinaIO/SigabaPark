import Definitions.Def_Foundations_SigChallengeIDPublicGame
import Definitions.Def_Foundations_SigChallengeIDCallMap

/-! # Native active identification reduction to the standard signature forgery game -/
namespace Foundations.SigChallengeIDNativeSecurity
open SigabaNeo SigabaNeo.Tape Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostState (State session prover verifier putGame close)
open SigChallengeIDPublicGame (oracle adversary)
open SigChallengeIDNativeSemantics (marked)
open SigChallengeIDRespondPrimitive (History response slot)
open SigChallengeIDFinishPrimitive (entry terminal done)
open SigChallengeIDSignatureJournalGame (host verify outcome forgery)
open SigChallengeIDResponseJournal (Core)

def project (s : State × History) : Core := (s.1.game,s.1.saved,s.2)
def sane (n : ℕ) (s : State × History) := SigChallengeIDSessionInvariant.valid n s.1.game ∧ marked s.1

theorem signing (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (vk sk w : W)
    (s : State) (log : History) :
    ((prover (oracle p q J n vk sk) n (J.machine Signature.Alg.sign).time w s log).map
      fun r => (r.1,project r.2)) =
      (ProbOracleComp.runWith (Signature.signOracle q J none sk) (response 0 ID.Attack.active n w s.game) log).map
        fun x => (x.1.1,(x.1.2,s.saved,x.2)) := by
  rw [SigChallengeIDNativeSemantics.prover_law _ false,PMF.map_comp]
  unfold response
  simp only [SigChallengeIDVerifierOpenPort.active,Bool.false_eq_true,ite_false]
  split
  · cases e : slot w s.game with
    | none => simp [ProbOracleComp.runWith_pure,project,putGame]
    | some v =>
      obtain ⟨i,c⟩ := v
      by_cases len : c.length=n
      · simp only [len,ite_true] at *
        simp only [SigChallengeIDNativeSemantics.call_map,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,SigChallengeIDPublicGame.sign,PMF.map_comp]
        unfold Signature.signOracle
        split
        · simp only [PMF.map_comp];apply Probability.PMF.map_congr_on_support
          intro z hz;simp [Function.comp_def,project,putGame,List.take_of_length_le (SigChallengeIDSigningRelay.sig_len q J sk c z hz)]
        · simp [project,putGame]
      · simp [len,ProbOracleComp.runWith_pure,project,putGame]
  · simp [ProbOracleComp.runWith_pure,project,putGame]

theorem step (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (vk sk : W)
    (hv : vk.length≤(J.machine Signature.Alg.keyGen).time) (i : Fin 5) (w : W) (s : State) (log : History)
    (hs : sane n (s,log)) :
    host (Signature.signOracle q J none sk) 0 n (verify p q J n vk) (ID.Attack.active.channels.get i,w) (project (s,log)) =
      (session (oracle p q J n vk sk) false n (J.machine Signature.Alg.sign).time (i,w) (s,log)).map
        (fun r => (r.1,project r.2)) := by
  let sig (_ : W) := PMF.pure ([] : W)
  let dec (_ _ : W) := PMF.pure ([] : W)
  fin_cases i
  · change ((SigChallengeIDSession.handler ID.Attack.active n sig dec (1,w) s.game).map _) = (PMF.pure _).map _
    rw [SigChallengeIDProverOpenPort.simulation _ rfl,PMF.pure_map,PMF.pure_map];rfl
  · exact (signing p q J n vk sk w s log).symm
  · change ((PMF.pure (([] : W),{s.game with impersonating:=true})).map _)= (PMF.pure _).map _
    rw [PMF.pure_map,PMF.pure_map];rfl
  · change ((SigChallengeIDSession.handler ID.Attack.active n sig dec (4,w) s.game).map _) =
      ((SigChallengeIDVerifierOpenPort.reply false n s.game).map _).map _
    have eq := SigChallengeIDVerifierOpenPort.sim false n sig dec w s.game hs.1
    change SigChallengeIDSession.handler ID.Attack.active n sig dec (4,w) s.game=_ at eq
    rw [eq,PMF.map_comp];rfl
  · change ((terminal (verify p q J n vk) w s.game s.saved).map _)= (verifier _ w s log).map _
    unfold terminal verifier
    cases e : entry w s.game with
    | none => simp [project]
    | some v =>
      obtain ⟨i,c,a,z⟩ := v
      dsimp only
      rw [SigChallengeIDPublicGame.verify_run p q J n vk sk c z log hv]
      simp only [PMF.map_comp,Function.comp_def]
      apply Probability.PMF.map_congr_on_support
      intro b _
      have law := SigChallengeIDNativeSemantics.decision s hs.2 i c a z (b==encBit true)
      have norm : (encBit (b==encBit true)==encBit true)=(b==encBit true) := by cases b==encBit true <;> rfl
      simp only [norm]
      exact congrArg (fun (r : W × State) => (r.1,project (r.2,log))) law

theorem whole (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (A : Machine 5) (vk sk : W) (hv : vk.length≤(J.machine Signature.Alg.keyGen).time) :
    (A.runWith (fun r => host (Signature.signOracle q J none sk) 0 n (verify p q J n vk)
      (ID.Attack.active.channels.get r.1,r.2)) (encodeTuple [ID.paramsWord p,vk]) ({},none,[])) =
      (A.runWith (session (oracle p q J n vk sk) false n (J.machine Signature.Alg.sign).time)
        (encodeTuple [ID.paramsWord p,vk]) (SigChallengeIDHostState.initial vk,[])).map (fun r => (r.1,project r.2)) := by
  apply SchnorrID.runWith_stateMap_inv _ _ project (sane n) _ _ (A.machine.runOracle A.time _)
    (SigChallengeIDHostState.initial vk,[]) ⟨SigChallengeIDSessionInvariant.initial n,rfl⟩
  · rintro ⟨i,w⟩ ⟨s,log⟩ hs;exact step p q J n vk sk hv i w s log hs
  · rintro ⟨i,w⟩ ⟨s,log⟩ hs r hr
    exact ⟨SigChallengeIDNativeSemantics.valid_step _ _ _ _ i w s log hs.1 r hr,
      SigChallengeIDNativeSemantics.step_marked _ _ _ _ i w s log hs.2 r hr⟩

theorem experiment (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (A : Machine 5) :
    Signature.forgeExp q J none (adversary p q J n A)=forgery p q J n A := by
  unfold Signature.forgeExp forgery
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have hv := (SigChallengeID.sig_sizes q J k hk).1
  rw [SigChallengeIDPublicGame.keyed p q J n A k.1 k.2 hv]
  have eq := whole p q J n A k.1 k.2 hv
  apply Eq.trans _ (congrArg (fun d => PMF.bind d (fun r => outcome q J k.1 r.2)) eq.symm)
  rw [PMF.bind_map,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  rintro ⟨out,s,log⟩ _
  change (match decodeArgs 2 (SigChallengeIDFirstWitnessTape.savedWord s.saved) with
    | some [m,z] => (Signature.verify q J k.1 m z).map (fun b => (some (m,z),log,b))
    | _ => PMF.pure (none,log,[])) = outcome q J k.1 (s.game,s.saved,log)
  cases e : s.saved with
  | none =>
    have parse : decodeArgs 2 ([] : W)=none := (SigChallengeIDRequestPacket.parser []).trans (if_neg (by decide))
    simp [SigChallengeIDFirstWitnessTape.savedWord,parse,outcome]
  | some v =>
    obtain ⟨c,z⟩ := v
    have parse : decodeArgs 2 (encodeTuple [c,z])=some [c,z] := CPACipher.decodeArgs_encodeTuple [c,z]
    simp only [SigChallengeIDFirstWitnessTape.savedWord,parse,outcome]

theorem security (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (hn : n∈q.msgLens)
    (A : Machine 5) :
    (ID.exp p (SigChallengeIDActiveCalls.signature p q J n) ID.Attack.active A).toOuterMeasure {x | x.2.won=true} ≤
      (Signature.forgeExp q J none (adversary p q J n A)).toOuterMeasure {o | Signature.Wins q o} +
      (A.time.choose 2 : ℕ)*((1 : ENNReal)/2^n) := by
  rw [experiment];exact SigChallengeIDSignatureJournalGame.security p q J n hn A

end Foundations.SigChallengeIDNativeSecurity
