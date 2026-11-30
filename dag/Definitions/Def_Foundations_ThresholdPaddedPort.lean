import Definitions.Def_Foundations_CramerShoup_RedQueryPhase
import Definitions.Def_Foundations_ThresholdSetupPacket

/-! # Running a threshold tape program on the same layout as arbitrary local machines -/
namespace Foundations.ThresholdPaddedPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR ElGamalM CSM
open CSM.QueryPhase
open GenericThresholdSig (Word)
open ThresholdSetupPacket (table)

def lifted (P : Prog 42) := .prim (.copy 0 39) ⨾ .prim (.clear 39) ⨾ P ⨾ .prim (.clear 0)

theorem lifted_run (P : Prog 42) (q st a s : Word) (law : run P (table q [] st)=table q a s) :
    run (lifted P) (Function.update (lv [] st) 39 q)=lv a s := by
  simp only [lifted,run_seq,run_prim,Prim.apply,Function.update_self]
  have start : Function.update (Function.update (Function.update (lv [] st) 39 q) 0 q) 39 []=table q [] st := by
    funext i;fin_cases i <;> rfl
  rw [start,law]
  funext i;fin_cases i <;> rfl

noncomputable def engine (ops : ℕ) (Mc : Machine) (T : ℕ) (P : Prog 42) :=
  (takePhase (Op:=Fin ops) T (eT Mc)).seq (view ops Mc (lifted P))

def clock (T B : ℕ) (P : Prog 42) := takeTime T+timeBoundT (lifted P) (fun _ => B)

noncomputable def routine (ops : ℕ) (Mc : Machine) (T B : ℕ) (P : Prog 42) :=
  fwdF (engine ops Mc T P) (clock T B P)

theorem runs {ops : ℕ} {τ : Type} (O : Fin ops × Word → StateT τ PMF Word)
    (Mc : Machine) (T B : ℕ) (P : Prog 42) (lf : P.LoopFree) (cf : P.CoinFree)
    (q st a s : Word) (hq : q.length≤T) (ht : T≤B) (hs : st.length≤B)
    (law : run P (table q [] st)=table q a s) :
    Relay.FwdRuns O (routine ops Mc T B P) (Inline.layout q [] st)
      (fun u => PMF.pure (Inline.layout q a s,u)) := by
  have fit := fits_upd (fits_lv (a:=[]) (w:=st) (B:=B) (by simp) hs) 39 (hq.trans ht)
  have l : (lifted P).LoopFree := ⟨trivial,trivial,lf,trivial⟩
  have c : (lifted P).CoinFree := by simp only [CoinFree,lifted,coinFreeB] at cf ⊢;simp [cf]
  have first := at_take ops Mc T q st
  rw [List.take_of_length_le (by omega : q.length≤T+1)] at first
  have second := at_view ops Mc (lifted P) l c B q _ fit
  rw [lifted_run P q st a s law] at second
  have sr : SRuns (engine ops Mc T P) (clock T B P) (fun z => z=G Mc q (lv [] st))
      (fun _ => pure (G Mc q (lv a s))) := by
    rintro _ rfl
    exact thenPure first second
  simpa only [routine,layout_G,ProbOracleComp.runWith_pure] using fwdRuns_of_sruns O _ _ sr _ rfl

theorem resources (ops : ℕ) (Mc : Machine) (T B : ℕ) (P : Prog 42) (lf : P.LoopFree) :
    (routine ops Mc T B P).time ≤ takeTime T+(P.pcount+3)*(2*(B+(P.pcount+3))+5) ∧
    Fintype.card (routine ops Mc T B P).State ≤ 2*T+10+60*(P.pcount+3) := by
  have l : (lifted P).LoopFree := ⟨trivial,trivial,lf,trivial⟩
  have cnt : (lifted P).pcount=P.pcount+3 := by simp [lifted,pcount];omega
  constructor
  · change clock T B P≤_
    have h := timeBoundT_le_pcount (lifted P) l (fun _ => B) (fun _ => le_refl B)
    rw [cnt] at h;unfold clock;omega
  · unfold routine engine
    rw [states_fwdF,Nat.card_sum,natCard_takePhase,natCard_prog]
    have h := DHM.size_le_of_loopFree l
    rw [cnt] at h;omega

end Foundations.ThresholdPaddedPort
