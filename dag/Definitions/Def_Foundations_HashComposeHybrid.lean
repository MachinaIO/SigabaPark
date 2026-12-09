import Definitions.Def_Foundations_HashComposeTrace
import Definitions.Def_Foundations_HashPrediction
import CslibFrontier.Probability.PMF.EventBind

/-! # Ideal outer function after a hidden hash
The two transcript distributions agree at every transcript with distinct hash
images for its distinct inputs. Bounds on hash collisions are needed only under
the independent ideal transcript, even for an adaptive distinguisher. -/
namespace Foundations.HashComposeHybrid
open SigabaNeo Cslib HashComposeTrace EncodedPRF
open scoped ENNReal

private noncomputable def event {α : Type} (D : PMF α) (E : Set α) := (D.toOuterMeasure E).toReal

theorem difference {α : Type} (R I : PMF α) (bad E : Set α)
    (agree : ∀ z ∉ bad, R z=I z) :
    |event R E - event I E| ≤ event I bad := by
  classical
  have one (S : Set α) : event I S ≤ event R S + event I bad := by
    have le : I.toOuterMeasure S ≤ R.toOuterMeasure S + I.toOuterMeasure bad := by
      rw [PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply,← ENNReal.tsum_add]
      apply ENNReal.tsum_le_tsum
      intro z
      by_cases hz : z ∈ bad <;> by_cases hs : z ∈ S <;> simp [hs,hz,Set.indicator,agree z]
    exact ENNReal.toReal_le_add le (Probability.PMF.toOuterMeasure_ne_top R _)
      (Probability.PMF.toOuterMeasure_ne_top I _)
  have hR := Probability.PMF.toOuterMeasure_toReal_add_compl R E
  have hI := Probability.PMF.toOuterMeasure_toReal_add_compl I E
  change event R E + event R (Eᶜ) = 1 at hR
  change event I E + event I (Eᶜ) = 1 at hI
  exact abs_sub_le_iff.mpr ⟨by linarith [one Eᶜ],by linarith [one E]⟩

theorem ideal_switch {M X Y K : Type} [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (μ : PMF K) (h : K → M → X) (a : Tree M Y) (δ : ℝ)
    (hδ : 0 ≤ δ) (fail : ∀ f : M → Y,
      prob μ (fun k => ¬ Set.InjOn (h k) (((record f a).2.map Prod.fst).toFinset : Set M)) ≤ δ) :
    let U := Probability.PMF.uniformOfFintype (X → Y)
    let V := Probability.PMF.uniformOfFintype (M → Y)
    |prob (μ.bind fun k => U.map fun g => (transcript (g ∘ h k) a).1) (·=true) -
      prob (V.map fun f => (transcript f a).1) (·=true)| ≤ δ := by
  classical
  let U := Probability.PMF.uniformOfFintype (X → Y)
  let V := Probability.PMF.uniformOfFintype (M → Y)
  let P := V.map fun f => record f a
  let R := μ.bind fun k => (U.map (fun g => record (g ∘ h k) a)).map (k,·)
  let I := μ.bind fun k => P.map (k,·)
  let bad : Set (K × View M Y) := {z | ¬ Set.InjOn (h z.1) ((z.2.2.map Prod.fst).toFinset : Set M)}
  let E : Set (K × View M Y) := {z | z.2.1=true}
  have equal (z : K × View M Y) (hz : z ∉ bad) : R z = I z := by
    change ¬ ¬ Set.InjOn (h z.1) ((z.2.2.map Prod.fst).toFinset : Set M) at hz
    unfold R I P
    rw [Probability.PMF.bind_map_prodMk_apply,Probability.PMF.bind_map_prodMk_apply,atom _ _ z.2 (not_not.mp hz)]
  have form : I = V.bind fun f => μ.map fun k => (k,record f a) := by
    unfold I P
    simp only [PMF.map_comp,Function.comp_def,←PMF.bind_pure_comp,PMF.bind_bind,PMF.pure_bind]
    exact PMF.bind_comm .. 
  have hb : event I bad ≤ δ := by
    rw [form]
    unfold event
    apply (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) hδ).mp
    apply Probability.PMF.toOuterMeasure_bind_le
    intro f
    rw [PMF.toOuterMeasure_map_apply]
    exact (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) hδ).mpr (fail f)
  have hh (f : M → Y) : (record f a).1 = (transcript f a).1 := congrArg Prod.fst (erases f a)
  let bit := fun z : K × View M Y => z.2.1
  have obs (D : PMF (K × View M Y)) : event D E = prob (D.map bit) (·=true) := by
    unfold event prob; rw [PMF.toOuterMeasure_map_apply]; rfl
  have hr : R.map bit = μ.bind fun k => U.map fun g => (transcript (g ∘ h k) a).1 := by
    unfold R
    simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,bit,hh]
  have hi : I.map bit = V.map fun f => (transcript f a).1 := by
    rw [form,PMF.map_bind,← PMF.bind_pure_comp]
    apply congrArg (PMF.bind V)
    funext f
    simp only [PMF.map_comp,Function.comp_def,bit,hh,← PMF.bind_pure_comp,PMF.bind_bind,PMF.pure_bind,PMF.bind_const,Function.comp_apply]
  have hd := difference R I bad E equal
  rw [obs R,obs I,hr,hi] at hd
  exact hd.trans hb

end Foundations.HashComposeHybrid
