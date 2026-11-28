import Definitions.Def_LatticeAttack_Research_Wall1_SlackTripleDefectMass

set_option autoImplicit true

/-! Every three-element input support is represented by an ordered candidate tuple. -/
noncomputable section
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset OrderedFiberTuples
open scoped Classical

theorem mem_tripleInputLabels_iff {k : ℕ} (T : Finset (Candidate k))
    (s : Fin 3 → Fin k → ℤ) :
    s ∈ tripleInputLabels T ↔ Function.Injective s ∧ ∀ i, s i ∈ T.image Prod.snd := by
  constructor
  · intro hs
    obtain ⟨e, he, rfl⟩ := mem_image.mp hs
    exact ⟨(mem_filter.mp he).2, fun i ↦ mem_image.mpr ⟨(e i).val, (e i).property, rfl⟩⟩
  · rintro ⟨hs, hm⟩
    choose z hz hin using fun i ↦ mem_image.mp (hm i)
    let e : orderedTuples T 3 :=
      ⟨fun i ↦ ⟨z i, hz i⟩, fun i j hij ↦ hs (by
        have he := congrArg (fun x : T ↦ x.val.2) hij
        simpa only [hin] using he)⟩
    have he : (fun i ↦ (e i).val.2) = s := funext hin
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, he.symm ▸ hs⟩, he⟩

theorem triple_support_image {k : ℕ} (T : Finset (Candidate k)) :
    (tripleInputLabels T).image (fun s ↦ ({s 0, s 1, s 2} : Finset (Fin k → ℤ))) =
      ((T.image Prod.snd).powerset.filter fun S ↦ S.card = 3) := by
  ext S
  constructor
  · intro hS
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hS
    obtain ⟨hi, hm⟩ := (mem_tripleInputLabels_iff T s).mp hs
    apply mem_filter.mpr
    constructor
    · apply mem_powerset.mpr
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hm 0
      · exact hm 1
      · exact hm 2
    · apply card_eq_three.mpr
      exact ⟨s 0, s 1, s 2, hi.ne (by decide), hi.ne (by decide), hi.ne (by decide), rfl⟩
  · intro hS
    obtain ⟨hsub, hcard⟩ := mem_filter.mp hS
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hcard
    let s : Fin 3 → Fin k → ℤ := ![a,b,c]
    have hi : Function.Injective s := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [s]
    have hm : ∀ i, s i ∈ T.image Prod.snd := by
      intro i
      apply (mem_powerset.mp hsub)
      fin_cases i <;> simp [s]
    exact mem_image.mpr ⟨s, (mem_tripleInputLabels_iff T s).mpr ⟨hi, hm⟩, rfl⟩

end SigabaNeo.Wall1.RawPrefixOccupancy

namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset RawPrefixOccupancy CenteredPrefixOccupancy CubicLogDefect
open scoped Classical

/-- A conservative unordered bound; the factor-six improvement is not used. -/
theorem slack_triple_support_sum_le (n : ℕ) :
    ∑ S ∈ ((centeredBall 119 slackRadius).image Prod.snd).powerset.filter
        (fun S ↦ S.card = 3),
      |((n+1).factorial : ℝ) * rawExactSupport (by decide : 119 ≤ 512)
        (centeredBall 119 slackRadius) (n+1) S| ≤
      (n.factorial : ℝ) * (((2 : ℝ)/10^30) * recurrenceEnvelope (9/10^300) n) := by
  rw [← triple_support_image]
  apply le_trans _ (slack_ordered_triple_support_sum_le n)
  exact sum_image_le_of_nonneg (fun S _ ↦ abs_nonneg
    (((n+1).factorial : ℝ) * rawExactSupport (by decide : 119 ≤ 512)
      (centeredBall 119 slackRadius) (n+1) S))

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.triple_support_image
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_triple_support_sum_le
