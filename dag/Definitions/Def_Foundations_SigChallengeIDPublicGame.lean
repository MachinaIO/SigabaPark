import Definitions.Def_Foundations_SigChallengeIDPublicMachine
import Definitions.Def_Foundations_SigChallengeIDHostExecution
import Definitions.Def_Foundations_SigChallengeIDSignatureJournalGame

/-! # Signature setup, bounded accepting submissions, and the actual public verification kernel -/
namespace Foundations.SigChallengeIDPublicGame
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open SigChallengeIDControlPorts (W)
open SigChallengeIDRespondPrimitive (History)
open SigChallengeIDSignatureJournalGame (verify)
open MultiTapeTM (frame)

noncomputable def verifier (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) :=
  (SigChallengeIDActiveCalls.signature p q J n).machine ID.Alg.verify2
noncomputable def bound (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) :=
  SigChallengeIDActiveCalls.cap p (Signature.paramsWord q) n (J.machine Signature.Alg.keyGen).time (J.machine Signature.Alg.sign).time
noncomputable def oracle (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (vk sk : W) :=
  SigChallengeIDPublicMachine.channels (Signature.signOracle q J none sk) (verifier p q J n)
    (encodeTuple [ID.paramsWord p,vk]) (J.machine Signature.Alg.sign).time

theorem sign (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (vk sk m : W) (s : History) :
    oracle p q J n vk sk (0,m) s=Signature.signOracle q J none sk (0,m) s := by
  unfold oracle SigChallengeIDPublicMachine.channels
  simp only [ite_true]
  unfold Signature.signOracle
  split
  · rw [PMF.map_comp]
    apply Probability.PMF.map_congr_on_support
    intro z hz
    simp [Function.comp_def,List.take_of_length_le (SigChallengeIDSigningRelay.sig_len q J sk m z hz)]
  · simp

theorem verify_run (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (vk sk c z : W) (log : History) (hv : vk.length≤(J.machine Signature.Alg.keyGen).time) :
    oracle p q J n vk sk (1,encodeTuple [c,z]) log =
      (verify p q J n vk c z).map fun b => (encBit (b==encBit true),log) := by
  let I := SigChallengeIDActiveCalls.signature p q J n
  have call := (SigChallengeIDActiveCalls.calls p (Signature.paramsWord q) n (J.machine Signature.Alg.keyGen).time
    ((GlueP.wordMP (encodeTuple [Signature.paramsWord q])).andThenLin (J.machine Signature.Alg.keyGen))
    (J.machine Signature.Alg.sign) (J.machine Signature.Alg.verify) (J.deterministic _ rfl) vk c z hv).2
  have e : ID.verify2 p I vk c z=verify p q J n vk c z := by
    change _=if _ then _ else _
    simp only [Signature.verify,Glue.out1_eq_map J Signature.Alg.verify rfl];exact call
  simp (config:={decide:=true}) only [oracle,SigChallengeIDPublicMachine.channels,ite_false]
  rw [←e,ID.verify2,Glue.out1_eq_map I ID.Alg.verify2 rfl,PMF.map_comp]
  simp only [encodeTuple_cons,encodeTuple_nil,List.append_nil,List.append_assoc]
  change PMF.map _ ((I.machine ID.Alg.verify2).run _) = PMF.map _ ((I.machine ID.Alg.verify2).run _)
  apply Probability.PMF.map_congr_on_support
  intro w _
  exact Prod.ext (SigChallengeIDPublicPort.accepts w) rfl

theorem accepts (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (vk sk : W)
    (hv : vk.length≤(J.machine Signature.Alg.keyGen).time) :
    SigChallengeIDHostExecution.AcceptBound (oracle p q J n vk sk) (bound p q J n) := by
  intro c z log r hr ok
  rw [verify_run _ _ _ _ _ _ _ _ _ hv] at hr
  unfold verify at hr
  split at hr
  next h =>
    have len : (encodeTuple [c,z]).length≤(encodeTuple [ID.paramsWord p,vk,c,z]).length := by simp [encodeTuple_cons];omega
    exact len.trans h
  next =>
    simp [encBit] at hr
    simp [hr,encBit] at ok

def viewSize (pw : W) (K : ℕ) := 2*(pw.length+K)+2
noncomputable def host (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (A : Machine 5) :=
  let K := (J.machine Signature.Alg.keyGen).time
  SigChallengeIDHostExecution.machine false (ID.paramsWord p) n (J.machine Signature.Alg.sign).time
    (viewSize (ID.paramsWord p) K) (viewSize (Signature.paramsWord q) K) (bound p q J n) A
noncomputable def adversary (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (A : Machine 5) :=
  SigChallengeIDPublicMachine.machine (verifier p q J n) (ID.paramsWord p) (frame (Signature.paramsWord q)).length
    (viewSize (Signature.paramsWord q) (J.machine Signature.Alg.keyGen).time) (J.machine Signature.Alg.sign).time (host p q J n A)

theorem keyed (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (A : Machine 5)
    (vk sk : W) (hv : vk.length≤(J.machine Signature.Alg.keyGen).time) :
    (adversary p q J n A).runWith (Signature.signOracle q J none sk) (encodeTuple [Signature.paramsWord q,vk]) [] =
      (A.runWith (SigChallengeIDHostState.session (oracle p q J n vk sk) false n (J.machine Signature.Alg.sign).time)
        (encodeTuple [ID.paramsWord p,vk]) (SigChallengeIDHostState.initial vk,[])).map
        (fun r => (SigChallengeIDFirstWitnessTape.savedWord r.2.1.saved,r.2.2)) := by
  have len (w : W) : (encodeTuple [w,vk]).length≤viewSize w (J.machine Signature.Alg.keyGen).time := by
    rw [PRFMAC.length_two];dsimp [viewSize];omega
  have field : (frame vk).length≤viewSize (Signature.paramsWord q) (J.machine Signature.Alg.keyGen).time := by
    simp [viewSize];omega
  rw [adversary,SigChallengeIDPublicMachine.run _ _ _ _ _ _ _ _ _ (len _),SigChallengeIDPublicMachine.supported _ _ _ _ field]
  change (host p q J n A).runWith (oracle p q J n vk sk) _ _=_
  rw [host,SigChallengeIDHostExecution.run _ _ _ _ _ _ _ _ _ _ _ (len _) (by rw [SigChallengeIDBootstrap.canonical];exact len _) (accepts p q J n vk sk hv)]
  · rw [SigChallengeIDBootstrap.canonical]

end Foundations.SigChallengeIDPublicGame
