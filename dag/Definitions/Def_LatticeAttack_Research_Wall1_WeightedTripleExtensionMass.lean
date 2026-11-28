import Definitions.Def_LatticeAttack_Research_Wall1_QuadrupleJointDefectMass
import Definitions.Def_LatticeAttack_Research_Wall1_TripleSupportImage

set_option autoImplicit true

/-! Marginal-weighted triple extensions over ordered input quadruples. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset
open scoped Classical

theorem quadrupleInputLabels_properties {k : ℕ} (T : Finset (Candidate k))
    (s : Fin 4 → Fin k → ℤ) (hs : s ∈ quadrupleInputLabels T) :
    Function.Injective s ∧ ∀ i, s i ∈ T.image Prod.snd := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hs
  exact ⟨(mem_filter.mp he).2, fun i ↦ mem_image.mpr ⟨(e i).val, (e i).property, rfl⟩⟩

theorem singleton_omission_injective {α : Type*} (a : Fin 4) :
    Function.Injective (fun s : Fin 4 → α ↦ (s a, s ∘ a.succAbove)) := by
  intro s t he
  funext i
  by_cases hi : i = a
  · subst i
    exact congrArg Prod.fst he
  · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hi
    have h := congrFun (congrArg Prod.snd he) j
    simpa only [Function.comp_apply, hj] using h

end SigabaNeo.Wall1.RawPrefixOccupancy
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset RawPrefixOccupancy CenteredPrefixOccupancy
open scoped Classical

abbrev slackInputProbability (s : Fin 119 → ℤ) : ℝ :=
  inputHitProbability (by decide : 119 ≤ 512) (centeredBall 119 slackRadius) s

def slackOmittedDefect (s : Fin 4 → Fin 119 → ℤ) (a : Fin 4) : ℝ :=
  slackTripleDefect (s (a.succAbove 0)) (s (a.succAbove 1)) (s (a.succAbove 2))

lemma slackInputProbability_nonneg (s : Fin 119 → ℤ) : 0 ≤ slackInputProbability s := by
  unfold slackInputProbability
  rw [inputHitProbability_eq_fiber _ _ (fun z hz ↦ ((mem_centeredBall slackRadius z).mp hz).1)]
  positivity

theorem slack_weighted_triple_extension_mass_le (a : Fin 4) :
    ∑ s ∈ quadrupleInputLabels (centeredBall 119 slackRadius),
      slackInputProbability (s a) * |slackOmittedDefect s a| ≤ (238 : ℝ)/10^30 := by
  let L := (centeredBall 119 slackRadius).image Prod.snd
  let Q := quadrupleInputLabels (centeredBall 119 slackRadius)
  let J := tripleInputLabels (centeredBall 119 slackRadius)
  let w := fun t : Fin 3 → Fin 119 → ℤ ↦ |slackTripleDefect (t 0) (t 1) (t 2)|
  have hm : Q.image (fun s ↦ (s a,s ∘ a.succAbove)) ⊆ L ×ˢ J := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hl⟩ := quadrupleInputLabels_properties _ s hs
    apply mem_product.mpr
    refine ⟨hl a, (mem_tripleInputLabels_iff _ _).mpr ⟨?_, ?_⟩⟩
    · exact hi.comp Fin.succAbove_right_injective
    · exact fun i ↦ hl (a.succAbove i)
  have h := sum_le_sum_of_injOn (s := Q) (t := L ×ˢ J)
    (f := fun s ↦ slackInputProbability (s a) * w (s ∘ a.succAbove))
    (g := fun x ↦ slackInputProbability x.1 * w x.2)
    (fun s ↦ (s a,s ∘ a.succAbove)) (singleton_omission_injective a).injOn hm
    (fun s _ ↦ le_refl (slackInputProbability (s a) * w (s ∘ a.succAbove))) (fun x _ _ ↦ mul_nonneg (slackInputProbability_nonneg _) (abs_nonneg _))
  have hprod : (∑ x ∈ L ×ˢ J, slackInputProbability x.1 * w x.2) =
      (∑ x ∈ L, slackInputProbability x) * ∑ t ∈ J, w t := by
    rw [sum_product]
    simp_rw [← mul_sum]
    rw [← sum_mul]
  rw [hprod] at h
  apply h.trans
  have hp : (∑ x ∈ L, slackInputProbability x) ≤ 119 := by
    simpa using slack_inputHitProbability_power_sum_le 0
  have hw0 : 0 ≤ ∑ t ∈ J, w t := sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hh := mul_le_mul hp slack_triple_defect_mass_le_numeric hw0 (by norm_num : (0:ℝ) ≤ 119)
  exact hh.trans (by norm_num)

/-- Joint four-hit defect with all four marginal-weighted triple defects removed. -/
def slackConnectedFourthDefect (s : Fin 4 → Fin 119 → ℤ) : ℝ :=
  quadrupleJointDefect (by decide : 119 ≤ 512) (centeredBall 119 slackRadius) s -
    ∑ a : Fin 4, slackInputProbability (s a) * slackOmittedDefect s a

theorem slack_connectedFourthDefect_mass_le_numeric :
    ∑ s ∈ quadrupleInputLabels (centeredBall 119 slackRadius),
      |slackConnectedFourthDefect s| ≤ (7 : ℝ)/10^27 := by
  have hp (s : Fin 4 → Fin 119 → ℤ) : |slackConnectedFourthDefect s| ≤
      |quadrupleJointDefect (by decide : 119 ≤ 512) (centeredBall 119 slackRadius) s| +
        ∑ a : Fin 4, slackInputProbability (s a) * |slackOmittedDefect s a| := by
    unfold slackConnectedFourthDefect
    apply (abs_sub _ _).trans
    apply add_le_add le_rfl
    apply (abs_sum_le_sum_abs _ _).trans_eq
    apply sum_congr rfl
    intro a _
    rw [abs_mul, abs_of_nonneg (slackInputProbability_nonneg _)]
  have h := sum_le_sum (fun s (_ : s ∈ quadrupleInputLabels (centeredBall 119 slackRadius)) ↦ hp s)
  rw [sum_add_distrib, sum_comm] at h
  have he : (∑ a : Fin 4, ∑ s ∈ quadrupleInputLabels (centeredBall 119 slackRadius),
      slackInputProbability (s a) * |slackOmittedDefect s a|) ≤ 4*((238 : ℝ)/10^30) := by
    calc
      _ ≤ ∑ _a : Fin 4, (238 : ℝ)/10^30 :=
        sum_le_sum (fun a _ ↦ slack_weighted_triple_extension_mass_le a)
      _ = _ := by simp
  have hj := slack_quadrupleJointDefect_mass_le_numeric
  linarith

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_weighted_triple_extension_mass_le

#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_connectedFourthDefect_mass_le_numeric
