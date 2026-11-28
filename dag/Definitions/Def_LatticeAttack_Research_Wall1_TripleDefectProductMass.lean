import Definitions.Def_LatticeAttack_Research_Wall1_TripleSupportImage

set_option autoImplicit true

/-! Products of distinct overlapping triple defects are bounded by the squared total mass. -/
noncomputable section
namespace SigabaNeo.Wall1.TripleDefectProductMass
open Finset
open scoped Classical

theorem sum_product_le_square {α β : Type*} [DecidableEq β]
    (Q : Finset α) (L : Finset β) (g h : α → β) (w : β → ℝ)
    (hw : ∀ b, 0 ≤ w b) (hg : ∀ a ∈ Q, g a ∈ L) (hh : ∀ a ∈ Q, h a ∈ L)
    (hinj : Set.InjOn (fun a ↦ (g a,h a)) Q) :
    ∑ a ∈ Q, w (g a)*w (h a) ≤ (∑ b ∈ L, w b)^2 := by
  have he : (Q.image (fun a ↦ (g a,h a))) ⊆ L ×ˢ L := by
    rintro _ hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    exact mem_product.mpr ⟨hg a ha, hh a ha⟩
  have hb := sum_le_sum_of_injOn (f := fun a ↦ w (g a)*w (h a))
    (g := fun b : β × β ↦ w b.1*w b.2) (fun a ↦ (g a,h a)) hinj he
    (fun _ _ ↦ le_rfl) (fun b _ _ ↦ mul_nonneg (hw _) (hw _))
  apply hb.trans_eq
  rw [sum_product]
  simp_rw [← mul_sum]
  rw [← sum_mul, pow_two]

theorem omitted_pair_injective {α : Type*} (a b : Fin 4) (hab : a ≠ b) :
    Function.Injective (fun s : Fin 4 → α ↦ (s ∘ a.succAbove, s ∘ b.succAbove)) := by
  intro s t he
  funext i
  by_cases hi : i = a
  · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (hi ▸ hab)
    have h := congrFun (congrArg Prod.snd he) j
    simpa only [Function.comp_apply, hj] using h
  · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hi
    have h := congrFun (congrArg Prod.fst he) j
    simpa only [Function.comp_apply, hj] using h

end SigabaNeo.Wall1.TripleDefectProductMass
#print axioms SigabaNeo.Wall1.TripleDefectProductMass.sum_product_le_square
#print axioms SigabaNeo.Wall1.TripleDefectProductMass.omitted_pair_injective

namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset RawPrefixOccupancy CenteredPrefixOccupancy OrderedFiberTuples
open TripleDefectProductMass
open scoped Classical

def omittedTriple (e : orderedTuples ((centeredBall 119 slackRadius).image Prod.snd) 4)
    (a : Fin 4) : Fin 3 → Fin 119 → ℤ := fun j ↦ (e (a.succAbove j)).val

lemma omittedTriple_mem (e : orderedTuples ((centeredBall 119 slackRadius).image Prod.snd) 4)
    (a : Fin 4) : omittedTriple e a ∈ tripleInputLabels (centeredBall 119 slackRadius) := by
  apply (mem_tripleInputLabels_iff _ _).mpr
  constructor
  · intro i j he
    apply Fin.succAbove_right_injective
    apply e.injective
    exact Subtype.ext he
  · exact fun j ↦ (e (a.succAbove j)).property

/-- Each of the six distinct pairs of triple defects in the quartic identity obeys this bound. -/
theorem slack_omittedTriple_product_mass_le (a b : Fin 4) (hab : a ≠ b) :
    ∑ e : orderedTuples ((centeredBall 119 slackRadius).image Prod.snd) 4,
      |slackTripleDefect (omittedTriple e a 0) (omittedTriple e a 1) (omittedTriple e a 2)| *
      |slackTripleDefect (omittedTriple e b 0) (omittedTriple e b 1) (omittedTriple e b 2)| ≤
        (4 : ℝ)/10^60 := by
  let w := fun s : Fin 3 → Fin 119 → ℤ ↦ |slackTripleDefect (s 0) (s 1) (s 2)|
  have hinj : Set.InjOn (fun e ↦ (omittedTriple e a, omittedTriple e b))
      (↑(univ : Finset (orderedTuples ((centeredBall 119 slackRadius).image Prod.snd) 4))) := by
    intro e _ f _ he
    have ht := @omitted_pair_injective (Fin 119 → ℤ) a b hab
      (fun i ↦ (e i).val) (fun i ↦ (f i).val) he
    apply Function.Embedding.ext
    intro i
    exact Subtype.ext (congrFun ht i)
  have h := sum_product_le_square univ (tripleInputLabels (centeredBall 119 slackRadius))
    (fun e ↦ omittedTriple e a) (fun e ↦ omittedTriple e b) w
    (fun _ ↦ abs_nonneg _) (fun e _ ↦ omittedTriple_mem e a)
    (fun e _ ↦ omittedTriple_mem e b) hinj
  apply h.trans
  have h0 : 0 ≤ ∑ s ∈ tripleInputLabels (centeredBall 119 slackRadius), w s :=
    sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hb := pow_le_pow_left₀ h0 slack_triple_defect_mass_le_numeric 2
  apply hb.trans
  norm_num

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_omittedTriple_product_mass_le
