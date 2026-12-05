import Definitions.Def_Foundations_FSSavedRun

/-! # From the joint native history to the challenge rows of multi-extraction
A fresh public hash obtains an independent challenge and installs it in the saved
state. For an absent, cached, or otherwise ineligible slot the coupling pads the
challenge and records no response. No conditioning on acceptance is needed. -/
namespace Foundations.FSSavedRows
open Cslib SigabaNeo ROM FSSavedRun FSMultiReplay
open scoped ENNReal
variable {Q σ α : Type}
variable (O : Q → StateT σ PMF Word) (fresh : Q → σ → Bool)
    (install : Q → σ → Word → σ) (select : Q → σ → Word → α × σ → Option Word)

def view (dummy : Word) (v : Cut Q σ α × Option Word × (α × σ)) : Cut Q σ α × Reply :=
  (v.1,match v.1,v.2.1 with
  | .inr (q,s,_),some c => if fresh q s then (c,select q s c v.2.2) else (dummy,none)
  | _,_ => (dummy,none))

noncomputable def cont : Cut Q σ α → Word → PMF (Option Word)
  | .inl _,_ => PMF.pure none
  | .inr (q,s,k),c => if fresh q s then
      (ProbOracleComp.runWith O (k c) (install q s c)).map (select q s c) else PMF.pure none

noncomputable def paths (ℓ m : ℕ) (P : Split.Prog Q Word α) (s : σ) :=
  (walk O P s).bind fun h => (uniformWord ℓ).map fun d =>
    fun i : Fin m => view fresh select d (observe i.val h)

theorem one (ℓ : ℕ) (draw : ∀ q s, fresh q s=true →
    O q s = (uniformWord ℓ).map fun c => (c,install q s c)) (v : Cut Q σ α) :
    ((after O v).bind fun obs => (uniformWord ℓ).map fun d => view fresh select d obs) =
      (row ℓ (cont O fresh install select v)).map (v,·) := by
  cases v with
  | inl x => simp [after,view,cont,row,PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.map]
  | inr fr =>
    obtain ⟨q,s,k⟩ := fr
    by_cases e : fresh q s=true
    · simp [after,draw q s e,cont,view,row,e,PMF.map_bind,PMF.bind_map,PMF.bind_bind,
        PMF.map_comp,Function.comp_def,PMF.map,PMF.bind_const]
    · simp [after,cont,view,row,e,PMF.map_bind,PMF.bind_map,PMF.bind_bind,
        PMF.map_comp,Function.comp_def,PMF.map,PMF.bind_const]

theorem marginal (ℓ m : ℕ) (draw : ∀ q s, fresh q s=true →
    O q s = (uniformWord ℓ).map fun c => (c,install q s c))
    (P : Split.Prog Q Word α) (s : σ) (i : Fin m) :
    (paths O fresh select ℓ m P s).map (fun xs => xs i) =
    (pause O P s i.val).bind fun cut => (row ℓ (cont O fresh install select cut)).map (cut,·) := by
  have f := congrArg (fun law => PMF.bind law fun obs => (uniformWord ℓ).map fun d => view fresh select d obs)
    (factor O P s i.val)
  simp only [PMF.bind_map,PMF.bind_bind,Function.comp_def] at f
  simpa only [paths,PMF.map_comp,PMF.map_bind,Function.comp_def,one O fresh install select ℓ draw] using f

theorem failure (ℓ m n : ℕ) (draw : ∀ q s, fresh q s=true →
    O q s = (uniformWord ℓ).map fun c => (c,install q s c))
    (P : Split.Prog Q Word α) (s : σ) :
    (FSReplayFailure.joint ℓ n (paths O fresh select ℓ m P s)
      (fun _ => cont O fresh install select)).toOuterMeasure {v | ∃ i, v i=true} ≤
      m*ENNReal.ofReal (1/(2:ℝ)^ℓ+1/(n+1:ℝ)) := by
  apply FSReplayFailure.all_positions ℓ n _ (fun i => pause O P s i.val)
  exact marginal O fresh install select ℓ m draw P s

end Foundations.FSSavedRows
