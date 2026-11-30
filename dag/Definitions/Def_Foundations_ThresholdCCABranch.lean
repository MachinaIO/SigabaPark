import Definitions.Def_Foundations_ThresholdCCAJournalGate
import Definitions.Def_Foundations_ThresholdGuardedForward

/-! # Composing two forwarding engines under a compiled threshold request guard -/
namespace Foundations.ThresholdCCABranch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR ElGamalM CSM QueryPhase
open GenericThresholdSig (Word)
open ThresholdSigningRoute (clear)
variable {ops : ℕ} {S R τ : Type}

noncomputable def engine (Mc : Machine) (T : ℕ) (P : Prog 42)
    (yes : MultiTapePTM (nT Mc) Bool S (Fin ops)) (no : MultiTapePTM (nT Mc) Bool R (Fin ops)) :=
  ((takePhase (Op:=Fin ops) T (eT Mc)).seq (view ops Mc P)).seq
    (MultiTapePTM.branch (eW Mc 30) ((view ops Mc clear).seq yes) no)

def clock (T B t u : ℕ) (P : Prog 42) :=
  takeTime T+timeBoundT P (fun _ => B)+(timeBoundT clear (fun _ => B)+t+u+2)

def Cert (O : Fin ops × Word → StateT τ PMF Word) (Mc : Machine)
    (m : MultiTapePTM (nT Mc) Bool S (Fin ops)) (t : ℕ) (q st : Word)
    (μ : τ → PMF (Store (nT Mc) × τ)) : Prop :=
  ∃ F : Call (n:=nT Mc) (ops:=ops), At m t (G Mc q (lv [] st)) F ∧ ProbOracleComp.runWith O F=μ

theorem forwards [Finite S] (O : Fin ops × Word → StateT τ PMF Word) (Mc : Machine)
    (m : MultiTapePTM (nT Mc) Bool S (Fin ops)) (t : ℕ) (q st : Word)
    (μ : τ → PMF (Store (nT Mc) × τ)) (h : Cert O Mc m t q st μ) :
    Relay.FwdRuns O (fwdF m t) (Inline.layout q [] st) μ := by
  obtain ⟨F,atF,rfl⟩ := h
  simpa only [layout_G] using fwdRuns_of_sruns O m t (P:=fun v => v=G Mc q (lv [] st)) (F:=fun _ => F)
    (by rintro _ rfl;exact atF) _ rfl

theorem certify [Finite S] (O : Fin ops × Word → StateT τ PMF Word) (Mc : Machine)
    (m : MultiTapePTM (nT Mc) Bool S (Fin ops)) (t : ℕ) (q st : Word)
    (μ : τ → PMF (Store (nT Mc) × τ)) (h : ∃ F : Call (n:=nT Mc) (ops:=ops), At m t (G Mc q (lv [] st)) F)
    (runs : Relay.FwdRuns O (fwdF m t) (Inline.layout q [] st) μ) : Cert O Mc m t q st μ := by
  obtain ⟨F,hF⟩ := h
  have direct := forwards O Mc m t q st _ ⟨F,hF,rfl⟩
  exact ⟨F,hF,ThresholdGuardedForward.unique O _ _ _ _ direct runs⟩

theorem branch (O : Fin ops × Word → StateT τ PMF Word) (Mc : Machine)
    (yes : MultiTapePTM (nT Mc) Bool S (Fin ops)) (no : MultiTapePTM (nT Mc) Bool R (Fin ops))
    (T B t u : ℕ) (P : Prog 42) (lf : P.LoopFree) (cf : P.CoinFree) (q st : Word) (hit : Bool)
    (hq : q.length≤T) (ht : T≤B) (hs : st.length≤B) (hb : 1≤B)
    (gate : P.run (Function.update (lv [] st) 39 q)=Function.update (lv [] st) 30 (if hit then [true] else []))
    (μ : τ → PMF (Store (nT Mc) × τ))
    (accept : hit=true → Cert O Mc yes t q st μ) (reject : hit=false → Cert O Mc no u q st μ) :
    Cert O Mc (engine Mc T P yes no) (clock T B t u P) q st μ := by
  have init := at_take ops Mc T q st
  rw [List.take_of_length_le (by omega : q.length≤T+1)] at init
  have fit := fits_lv (a:=[]) (w:=st) (B:=B) (by simp) hs
  have test := at_view ops Mc P lf cf B q _ (fits_upd fit 39 (hq.trans ht))
  rw [gate] at test
  cases hit with
  | false =>
    obtain ⟨F,hF,law⟩ := reject rfl
    refine ⟨F,thenPure (thenPure init test) ?_,law⟩
    have nil : Function.update (lv [] st) 30 []=lv [] st := by
      simpa only [show lv [] st 30=[] by rfl] using Function.update_eq_self 30 (lv [] st)
    simp only [Bool.false_eq_true,ite_false,nil]
    apply MultiTapePTM.RunsWords.branch_nil _ _ (by simp [lv])
    exact hF.mono (by omega)
  | true =>
    obtain ⟨F,hF,law⟩ := accept rfl
    refine ⟨F,thenPure (thenPure init test) ?_,law⟩
    apply MultiTapePTM.RunsWords.branch_ne_nil _ _ (by simp)
    have wipe := at_view ops Mc clear (by trivial) (by rfl) B q _
      (fits_upd fit 30 (show ([true]:Word).length≤B from hb))
    have eqn : clear.run (Function.update (lv [] st) 30 [true])=lv [] st := by
      simp only [clear,run_prim,Prim.apply,Function.update_idem]
      simpa only [show lv [] st 30=[] by rfl] using Function.update_eq_self 30 (lv [] st)
    rw [eqn] at wipe
    exact (thenPure wipe hF).mono (by omega)

theorem bounds [Finite S] [Finite R] (Mc : Machine) (T B t u : ℕ) (P : Prog 42) (lf : P.LoopFree)
    (yes : MultiTapePTM (nT Mc) Bool S (Fin ops)) (no : MultiTapePTM (nT Mc) Bool R (Fin ops)) :
    let H := fwdF (engine Mc T P yes no) (clock T B t u P)
    H.time≤takeTime T+P.pcount*(2*(B+P.pcount)+5)+2*B+t+u+12 ∧
      Fintype.card H.State≤2*T+60*P.pcount+Nat.card S+Nat.card R+80 := by
  intro H
  constructor
  · have a := timeBoundT_le_pcount P lf (fun _ => B) (fun _ => le_refl B)
    have b := timeBoundT_le_pcount clear (by trivial) (fun _ => B) (fun _ => le_refl B)
    change timeBoundT clear _ ≤1*(2*(B+1)+5) at b
    change clock T B t u P≤_
    unfold clock;omega
  · have h := DHM.size_le_of_loopFree lf
    have c := DHM.size_le_of_loopFree (show clear.LoopFree by trivial)
    change clear.size≤60*1 at c
    unfold H engine
    rw [states_fwdF,Nat.card_sum,Nat.card_sum,natCard_takePhase]
    simp only [Nat.card_sum,natCard_option',natCard_prog]
    omega

end Foundations.ThresholdCCABranch
