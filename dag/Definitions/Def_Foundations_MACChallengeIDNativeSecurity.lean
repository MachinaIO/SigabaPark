import Definitions.Def_Foundations_MACChallengeIDNativeGame
import Definitions.Def_Foundations_SigChallengeIDCallMap
import Definitions.Def_Foundations_MACChallengeIDSessionJournal

/-! # Native weak-active identification reduction to MAC security with verification queries -/
namespace Foundations.MACChallengeIDNativeSecurity
open SigabaNeo SigabaNeo.Tape Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostState (State session prover verifier putGame close)
open MACChallengeIDNativeGame (oracle adversary bound)
open SigChallengeIDNativeSemantics (marked)
open SigChallengeIDRespondPrimitive (response slot record eligible)
open SigChallengeIDFinishPrimitive (entry done)
open SigChallengeIDResponseJournal (Core)
open VerificationReplay (Signed)
open MACChallengeIDSessionJournal (atk separate separateRun)

abbrev External := Signed × Signed × Bool
def project (s : State × External) : Core × (Signed × Bool) := ((s.1.game,s.1.saved,s.2.1.reverse),s.2.2)
def sane (n : ℕ) (s : State × External) := SigChallengeIDSessionInvariant.valid n s.1.game ∧ marked s.1

theorem signing (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (k w : W)
    (s : State) (localLog : Signed) (u : Signed × Bool) :
    ((prover (oracle p q J n k) n (J.machine MAC.Alg.sign).time w s (localLog,u)).map
      fun r => (r.1,project r.2)) =
      (ProbOracleComp.runWith (MAC.vqOracle q J k) (response MAC.signOp atk n w s.game) u).map
        fun x => (x.1.1,(x.1.2,s.saved,record localLog.reverse (eligible atk n w s.game) x.1.1),x.2) := by
  rw [SigChallengeIDNativeSemantics.prover_law _ true,PMF.map_comp]
  unfold response eligible
  simp only [SigChallengeIDVerifierOpenPort.active,ite_true,atk,Bool.true_and]
  split
  · cases e : slot w s.game with
    | none => simp [record,ProbOracleComp.runWith_pure,project,putGame]
    | some v =>
      obtain ⟨i,c⟩ := v
      by_cases len : c.length=n
      · simp only [len,ite_true,Option.bind_some,SigChallengeIDNativeSemantics.call_map,ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query,oracle,MACChallengeIDCachedMachine.oracle,MAC.signOp,PMF.map_comp]
        apply Probability.PMF.map_congr_on_support
        intro z hz
        simp [Function.comp_def,project,putGame,record,List.take_of_length_le (MACChallengeIDCachedGame.sign_length q J k c u z hz)]
      · simp [len,record,ProbOracleComp.runWith_pure,project,putGame]
  · simp [record,ProbOracleComp.runWith_pure,project,putGame]

theorem step (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (k : W)
    (i : Fin 5) (w : W) (s : State) (l : Signed) (u : Signed × Bool) (hs : sane n (s,l,u)) :
    separate p q.keyLen (bound p q J n) n (MAC.vqOracle q J k) (atk.channels.get i,w) (project (s,l,u)) =
      (session (oracle p q J n k) true n (J.machine MAC.Alg.sign).time (i,w) (s,l,u)).map (fun x => (x.1,project x.2)) := by
  let sig (_ : W) := PMF.pure ([] : W)
  let dec (_ _ : W) := PMF.pure ([] : W)
  fin_cases i
  · change ((SigChallengeIDSession.handler atk n sig dec (1,w) s.game).map _)=(PMF.pure _).map _
    rw [SigChallengeIDProverOpenPort.simulation _ rfl,PMF.pure_map,PMF.pure_map];rfl
  · exact (signing p q J n k w s l u).symm
  · change ((PMF.pure (([] : W),{s.game with impersonating:=true})).map _)=(PMF.pure _).map _
    rw [PMF.pure_map,PMF.pure_map];rfl
  · change ((SigChallengeIDSession.handler atk n sig dec (4,w) s.game).map _)=((SigChallengeIDVerifierOpenPort.reply true n s.game).map _).map _
    have eq := SigChallengeIDVerifierOpenPort.sim true n sig dec w s.game hs.1
    change SigChallengeIDSession.handler atk n sig dec (4,w) s.game=_ at eq
    rw [eq,PMF.map_comp];rfl
  · change (ProbOracleComp.runWith (MAC.vqOracle q J k) (SigChallengeIDFinishPrimitive.mac p q.keyLen (bound p q J n) l.reverse w s.game s.saved) u).map _=
      (verifier _ w s (l,u)).map _
    unfold SigChallengeIDFinishPrimitive.mac verifier
    cases e : entry w s.game with
    | none => simp [ProbOracleComp.runWith_pure,project]
    | some v =>
      obtain ⟨i,c,a,z⟩ := v
      have probe := MACChallengeIDNativeGame.probe p q J n k c z l.reverse u
      simp only [List.reverse_reverse] at probe
      dsimp only
      rw [probe]
      change (ProbOracleComp.runWith _ ((fun b => done s.game s.saved (i,c,a,z) (b==encBit true)) <$> _) u).map _=_
      rw [ProbOracleComp.runWith_map]
      simp only [PMF.map_comp,Function.comp_def]
      apply Probability.PMF.map_congr_on_support
      intro b _
      have law := SigChallengeIDNativeSemantics.decision s hs.2 i c a z (b.1==encBit true)
      exact congrArg (fun (r : W × State) => (r.1,project (r.2,l,b.2))) law

theorem whole (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ)
    (A : Machine 5) (k : W) :
    (A.runWith (fun r => separate p q.keyLen (bound p q J n) n (MAC.vqOracle q J k) (atk.channels.get r.1,r.2))
      (encodeTuple [ID.paramsWord p,[]]) ((({} : ID.GameState),none,[]),([],false))) =
      (A.runWith (session (oracle p q J n k) true n (J.machine MAC.Alg.sign).time)
        (encodeTuple [ID.paramsWord p,[]]) (SigChallengeIDHostState.initial [],[],[],false)).map (fun r => (r.1,project r.2)) := by
  apply SchnorrID.runWith_stateMap_inv _ _ project (sane n) _ _ (A.machine.runOracle A.time _)
    (SigChallengeIDHostState.initial [],[],[],false) ⟨SigChallengeIDSessionInvariant.initial n,rfl⟩
  · rintro ⟨i,w⟩ ⟨s,l,u⟩ hs;exact step p q J n k i w s l u hs
  · rintro ⟨i,w⟩ ⟨s,l,u⟩ hs r hr
    exact ⟨SigChallengeIDNativeSemantics.valid_step _ _ _ _ i w s (l,u) hs.1 r hr,
      SigChallengeIDNativeSemantics.step_marked _ _ _ _ i w s (l,u) hs.2 r hr⟩

theorem experiment (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (A : Machine 5) :
    MAC.vqExp q J (adversary p q J n A)=(uniformWord q.keyLen).bind (separateRun p q J n A) := by
  rw [MACChallengeIDNativeGame.experiment]
  apply Probability.PMF.bind_congr_on_support
  intro k _
  unfold separateRun
  dsimp only
  have eq := whole p q J n A k
  refine Eq.trans ?_ (congrArg (fun d => PMF.bind d _) eq.symm)
  rw [PMF.bind_map];rfl

theorem security (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (corr : MAC.Correct q J)
    (n : ℕ) (hn : n∈q.msgLens) (A : Machine 5) :
    (ID.exp p (SigChallengeIDActiveCalls.mac p q J n) atk A).toOuterMeasure {x | x.2.won=true} ≤
      (MAC.vqExp q J (adversary p q J n A)).toOuterMeasure {b | b=true}+
        (A.time.choose 2 : ℕ)*((1 : ENNReal)/2^n) := by
  rw [experiment];exact MACChallengeIDSessionJournal.separate_security p q J corr n hn A

end Foundations.MACChallengeIDNativeSecurity
