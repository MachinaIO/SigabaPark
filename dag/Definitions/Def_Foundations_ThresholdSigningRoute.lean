import Definitions.Def_Foundations_ThresholdSigningGate
import Definitions.Def_Foundations_ThresholdSigningPort

/-! # Routing a threshold signing query on the common machine layout -/
namespace Foundations.ThresholdSigningRoute
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR ElGamalM CSM QueryPhase
open GenericThresholdSig (Word)
open ThresholdSigningGate (gate allowed)
variable {ops : ℕ} {S : Type}
def clear : Prog 42 := .prim (.clear 30)
noncomputable def engine (Mc : Machine) (lens : Finset ℕ) (T : ℕ) (m : MultiTapePTM (nT Mc) Bool S (Fin ops)) :=
  ((takePhase (Op:=Fin ops) T (eT Mc)).seq (view ops Mc (gate lens T))).seq
    (MultiTapePTM.branch (eW Mc 30) ((view ops Mc clear).seq m) (MultiTapePTM.ofDeterministic (Tape.haltTM _)))

def clock (lens : Finset ℕ) (T B t : ℕ) :=
  takeTime T + timeBoundT (gate lens T) (fun _ => B) + (timeBoundT clear (fun _ => B)+t+1+1)

theorem run (Mc : Machine) (lens : Finset ℕ) (T B t : ℕ) (m : MultiTapePTM (nT Mc) Bool S (Fin ops))
    (q st : Word) (hq : q.length≤T) (ht : T≤B) (hs : st.length≤B) (hb : 1≤B)
    (F : Call (n:=nT Mc) (ops:=ops))
    (active : allowed lens q st=true → At m t (G Mc q (lv [] st)) F) :
    At (engine Mc lens T m) (clock lens T B t) (G Mc q (lv [] st))
      (if allowed lens q st then F else pure (G Mc q (lv [] st))) := by
  have ini := at_take ops Mc T q st
  rw [List.take_of_length_le (by omega : q.length≤T+1)] at ini
  have fit := fits_lv (a:=[]) (w:=st) (B:=B) (by simp) hs
  obtain ⟨lf,cf,_⟩ := ThresholdSigningGate.bounds lens T
  have test := at_view ops Mc (gate lens T) lf cf B q _ (fits_upd fit 39 (hq.trans ht))
  rw [ThresholdSigningGate.gate_run _ _ _ _ hq] at test
  apply thenPure (thenPure ini test)
  cases hit : allowed lens q st with
  | false =>
    simp only [hit,Bool.false_eq_true,ite_false] at *
    have nil : Function.update (lv [] st) 30 []=lv [] st := by
      simpa only [show lv [] st 30=[] by rfl] using Function.update_eq_self 30 (lv [] st)
    rw [nil]
    apply MultiTapePTM.RunsWords.branch_nil _ _ (by simp [lv])
    have halt : At (ops:=ops) (MultiTapePTM.ofDeterministic (Tape.haltTM (nT Mc))) 1 (G Mc q (lv [] st))
        (pure (G Mc q (lv [] st))) := Tape.runsWords_of_runFrom (Tape.haltTM_runFrom [] _ [])
    exact halt.mono (by omega)
  | true =>
    simp only [hit,ite_true] at *
    apply MultiTapePTM.RunsWords.branch_ne_nil _ _ (by simp)
    have clr := at_view ops Mc clear (by trivial) (by rfl) B q _
      (fits_upd fit 30 (show ([true]:Word).length≤B from hb))
    have wipe : clear.run (Function.update (lv [] st) 30 [true])=lv [] st := by
      simp only [clear,run_prim,Prim.apply,Function.update_idem]
      simpa only [show lv [] st 30=[] by rfl] using Function.update_eq_self 30 (lv [] st)
    rw [wipe] at clr
    exact (thenPure clr (active trivial)).mono (by omega)

theorem time_bound (lens : Finset ℕ) (T B t : ℕ) :
    clock lens T B t ≤ takeTime T+(3*T+8)*(2*(B+(3*T+8))+5)+2*(B+1)+t+10 := by
  obtain ⟨lf,_,cnt⟩ := ThresholdSigningGate.bounds lens T
  have h := timeBoundT_le_pcount (gate lens T) lf (fun _ => B) (fun _ => le_refl B)
  have c := timeBoundT_le_pcount clear (by trivial) (fun _ => B) (fun _ => le_refl B)
  change timeBoundT clear (fun _ => B) ≤ 1*(2*(B+1)+5) at c
  have mono : (gate lens T).pcount*(2*(B+(gate lens T).pcount)+5) ≤ (3*T+8)*(2*(B+(3*T+8))+5) := by gcongr
  unfold clock;omega

end Foundations.ThresholdSigningRoute
