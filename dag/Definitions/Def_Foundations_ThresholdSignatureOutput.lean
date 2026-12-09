import Definitions.Def_Foundations_ThresholdSignatureSession
import Definitions.Def_Foundations_ThresholdSignatureGate

/-! # Clipping the final port without changing a threshold forgery -/
namespace Foundations.ThresholdSignatureOutput
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR ElGamalM CSM QueryPhase
open GenericThresholdSig (Word)
open GenericThresholdSig (SecurityTrace.extract SecurityTrace.rows)
open ThresholdSignatureGate (valid parsed)
open ThresholdSetupPacket (table)

theorem submission_width (p : ThresholdSig.Params) (B j : ℕ) (q : Word) :
    (GenericThresholdSig.Adaptive.submission p B j q).length≤2*q.length+2*B+2 := by
  classical
  by_cases h : valid q=true
  · have eqn : encodeTuple (parsed q)=q := of_decide_eq_true h
    let m := MultiTapeTM.unframe q
    let w := MultiTapeTM.unframe (MultiTapeTM.dropFrame q)
    change encodeTuple [m,w]=q at eqn
    have hm : m.length≤q.length := by rw [←eqn];simp [GGM.length_encodeTuple'];omega
    have dec : decodeArgs 2 q=some [m,w] := by rw [←eqn];exact CPACipher.decodeArgs_encodeTuple [m,w]
    cases e : GenericThresholdSig.SecurityTrace.extract p.n p.t B j w with
    | none => simp [GenericThresholdSig.Adaptive.submission,GenericThresholdSig.Adaptive.candidate,dec,e]
    | some v =>
      have eh := e
      unfold GenericThresholdSig.SecurityTrace.extract at eh
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp eh
      have hv := GenericThresholdSig.ShareTape.parts_width B p.t _ z.2 (List.of_mem_zip (List.mem_of_find?_eq_some hz)).2
      simp [GenericThresholdSig.Adaptive.submission,GenericThresholdSig.Adaptive.candidate,dec,e,GGM.length_encodeTuple'];omega
  · have dec : decodeArgs 2 q=none := by simp [ThresholdSignatureGate.decode,h]
    simp [GenericThresholdSig.Adaptive.submission,GenericThresholdSig.Adaptive.candidate,dec]

theorem capped {ops : ℕ} {τ : Type} (O : Fin ops × Word → StateT τ PMF Word)
    (Mc : Machine) (T B : ℕ) (P : Prog 42) (lf : P.LoopFree) (cf : P.CoinFree)
    (q st a s : Word) (ht : T+1≤B) (hs : st.length≤B)
    (law : run P (table (q.take (T+1)) [] st)=table (q.take (T+1)) a s) :
    Relay.FwdRuns O (ThresholdPaddedPort.routine ops Mc T B P) (Inline.layout q [] st)
      (fun u => PMF.pure (Inline.layout q a s,u)) := by
  let v := q.take (T+1)
  have hq : v.length≤B := (List.length_take_le ..).trans ht
  have fit := fits_upd (fits_lv (a:=[]) (w:=st) (B:=B) (by simp) hs) 39 hq
  have l : (ThresholdPaddedPort.lifted P).LoopFree := ⟨trivial,trivial,lf,trivial⟩
  have c : (ThresholdPaddedPort.lifted P).CoinFree := by
    simp only [CoinFree,ThresholdPaddedPort.lifted,coinFreeB] at cf ⊢;simp [cf]
  have first := at_take ops Mc T q st
  have second := at_view ops Mc (ThresholdPaddedPort.lifted P) l c B q _ fit
  rw [ThresholdPaddedPort.lifted_run P v st a s law] at second
  have sr : SRuns (ThresholdPaddedPort.engine ops Mc T P) (ThresholdPaddedPort.clock T B P)
      (fun z => z=G Mc q (lv [] st)) (fun _ => pure (G Mc q (lv a s))) := by
    rintro _ rfl;exact thenPure first second
  simpa only [ThresholdPaddedPort.routine,layout_G,ProbOracleComp.runWith_pure] using fwdRuns_of_sruns O _ _ sr _ rfl

end Foundations.ThresholdSignatureOutput
