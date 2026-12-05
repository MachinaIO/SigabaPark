import Definitions.Def_Foundations_IDNamedFork
import CslibFrontier.Probability.PMF.Bind
/-! # Mass comparison for an unconditional two-pass postprocessor
Unsuccessful nominations place no constraint on the physical output. -/
namespace Foundations.IDForkDom
open Cslib Probability
open Classical in
theorem compare {r : ℕ} {S B Seed H X : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    (views : PMF S) (coins : PMF B) (seed : S → B → Seed) (run : Seed → (Fin r → H) → Option (Fin r) × X)
    (read : Option (Fin r × X × X) → PMF Bool) (noneLaw : read none=PMF.pure false)
    (finish : S → B → (Fin r → H) → (Fin r → H) → PMF Bool)
    (post : ∀ k∈views.support,∀ b∈coins.support,∀ v u j,
      (run (seed k b) v).1=some j → (run (seed k b) (Forking.splice j v u)).1=some j → v j≠u j →
      read (some (j,(run (seed k b) v).2,(run (seed k b) (Forking.splice j v u)).2))=finish k b v u) :
    ((Forking.fork (views.bind fun k => coins.map (seed k)) run).bind read) true≤
      (views.bind fun k => coins.bind fun b => (PMF.uniformOfFintype (Fin r → H)).bind fun v =>
        (PMF.uniformOfFintype (Fin r → H)).bind (finish k b v)) true := by
  unfold Forking.fork
  simp only [Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,PMF.bind_bind,
    PMF.bind_map,Function.comp_apply,PMF.pure_bind]
  apply PMF.bind_apply_mono_on_support;intro k hk
  apply PMF.bind_apply_mono_on_support;intro b hb
  apply PMF.bind_apply_mono_on_support;intro v _
  apply PMF.bind_apply_mono_on_support;intro u _
  cases e : (run (seed k b) v).1 with
  | none => simp [noneLaw,PMF.pure_apply]
  | some j =>
    by_cases w : (run (seed k b) (Forking.splice j v u)).1=some j ∧ v j≠u j
    · simp only [if_pos w,post k hk b hb v u j e w.1 w.2,le_refl]
    · simp [w,noneLaw,PMF.pure_apply]
end Foundations.IDForkDom
