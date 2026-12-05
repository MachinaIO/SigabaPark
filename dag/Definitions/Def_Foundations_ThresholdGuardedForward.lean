import Definitions.Def_Foundations_ThresholdSigningRoute

/-! # Composing guarded control with the joint law of a stateful forwarding routine -/
namespace Foundations.ThresholdGuardedForward
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR ElGamalM CSM QueryPhase MultiTapeMachine
open GenericThresholdSig (Word)
open ThresholdSigningRoute (engine clock)
open ThresholdSigningGate (allowed)
variable {ops k : ℕ} {τ S : Type}

theorem unique (O : Fin ops × Word → StateT τ PMF Word) (H : Relay.FwdRoutine k ops)
    (v : Store k) (μ ν : τ → PMF (Store k × τ)) (h : Relay.FwdRuns O H v μ) (g : Relay.FwdRuns O H v ν) : μ=ν := by
  funext u
  letI : Nonempty (Store k × τ) := ⟨v,u⟩
  let lift := fun r : Store k × τ => (fun i => tapeOfList (r.1 i),r.2)
  have inj : Function.Injective lift := by
    rintro ⟨x,a⟩ ⟨y,b⟩ eqn
    have e := Prod.mk.inj eqn
    exact Prod.ext (funext (fun i => MultiTapePTM.tapeOfList_injective (congrFun e.1 i))) e.2
  let cs := fun _ : Fin ops => ({} : Channel Bool)
  have eqn : (μ u).map lift=(ν u).map lift := (h cs (by simp [cs]) u).2.symm.trans (g cs (by simp [cs]) u).2
  have e := congrArg (PMF.map (Function.invFun lift)) eqn
  simpa only [PMF.map_comp,Function.invFun_comp inj,PMF.map_id] using e

noncomputable def routine [Finite S] (Mc : Machine) (lens : Finset ℕ) (T B t : ℕ)
    (m : MultiTapePTM (nT Mc) Bool S (Fin ops)) :=
  fwdF (engine Mc lens T m) (clock lens T B t)

theorem forwards [Finite S] (O : Fin ops × Word → StateT τ PMF Word)
    (Mc : Machine) (lens : Finset ℕ) (T B t : ℕ) (m : MultiTapePTM (nT Mc) Bool S (Fin ops))
    (q st : Word) (hq : q.length≤T) (ht : T≤B) (hs : st.length≤B) (hb : 1≤B)
    (μ : τ → PMF (Store (nT Mc) × τ))
    (active : allowed lens q st=true → (∃ F : Call (n:=nT Mc) (ops:=ops),At m t (G Mc q (lv [] st)) F) ∧
      Relay.FwdRuns O (fwdF m t) (Inline.layout q [] st) μ) :
    Relay.FwdRuns O (routine Mc lens T B t m) (Inline.layout q [] st)
      (if allowed lens q st then μ else fun u => PMF.pure (Inline.layout q [] st,u)) := by
  cases hit : allowed lens q st with
  | true =>
    obtain ⟨⟨F,hF⟩,ha⟩ := active hit
    have orig := fwdRuns_of_sruns O m t (P:=fun v => v=G Mc q (lv [] st)) (F:=fun _ => F)
      (by rintro _ rfl;exact hF) _ rfl
    rw [layout_G] at ha
    have eqn := unique O _ _ _ μ orig ha
    have atG := ThresholdSigningRoute.run Mc lens T B t m q st hq ht hs hb F (fun _ => hF)
    simp only [hit,ite_true] at atG
    have h := fwdRuns_of_sruns O _ _ (P:=fun v => v=G Mc q (lv [] st)) (F:=fun _ => F)
      (by rintro _ rfl;exact atG) _ rfl
    simpa only [routine,layout_G,eqn,ite_true] using h
  | false =>
    let F : Call (n:=nT Mc) (ops:=ops) := pure (G Mc q (lv [] st))
    have atG := ThresholdSigningRoute.run Mc lens T B t m q st hq ht hs hb F (by simp [hit])
    simp only [hit,Bool.false_eq_true,ite_false] at atG
    have h := fwdRuns_of_sruns O _ _ (P:=fun v => v=G Mc q (lv [] st)) (F:=fun _ => F)
      (by rintro _ rfl;exact atG) _ rfl
    simpa only [routine,F,ProbOracleComp.runWith_pure,layout_G,Bool.false_eq_true,ite_false] using h

end Foundations.ThresholdGuardedForward
