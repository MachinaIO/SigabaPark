import Definitions.Def_LatticeAttack_Research_Wall1_QuadrupleInputFiberCount
import Definitions.Def_LatticeAttack_Research_Wall1_SlackQuadrupleAbsoluteRankError

set_option autoImplicit true

/-! Actual four-hit probability minus its independent baseline, with absolute aggregate control. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset OrderedFiberTuples ControlledPlane TerminalProjection AffineGraphMoments
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

def quadrupleInputLabels {k : ℕ} (T : Finset (Candidate k)) : Finset (Fin 4 → Fin k → ℤ) :=
  (distinctInputQuadruples T).image (fun e i ↦ (e i).val.2)

def quadrupleJointDefect {k : ℕ} (hk : k ≤ 512) (T : Finset (Candidate k))
    (s : Fin 4 → Fin k → ℤ) : ℝ :=
  average (fun p : Sample × Column ↦ if ∀ i, inputHit hk T p.1 p.2 (s i) then 1 else 0) -
    ∏ i : Fin 4, inputHitProbability hk T (s i)

theorem quadrupleJointDefect_eq_grouped_rank_error {k : ℕ} (hk : k ≤ 512)
    (T : Finset (Candidate k))
    (hout : ∀ z ∈ T, ∀ j, -1664 ≤ z.1 j ∧ z.1 j ≤ 1664)
    (s : Fin 4 → Fin k → ℤ) (hs : Function.Injective s) :
    quadrupleJointDefect hk T s =
      ∑ e ∈ (distinctInputQuadruples T).filter (fun e ↦ (fun i ↦ (e i).val.2) = s),
        (rankWeight (fun i ↦ rawAffinePoint (e i).val) - 1/(3329 : ℝ)^1600) := by
  have he : (distinctInputQuadruples T).filter (fun e ↦ (fun i ↦ (e i).val.2) = s) =
      (univ : Finset (orderedTuples T 4)).filter (fun e ↦ (fun i ↦ (e i).val.2) = s) := by
    ext e
    simp only [distinctInputQuadruples, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h ↦ h.2
    · intro h
      exact ⟨h.symm ▸ hs, h⟩
  unfold quadrupleJointDefect
  rw [input_hits_probability_eq_rank_sum hk T hout s hs,
    ← quadrupleInputFiber_normalized_card hk T hout s hs, sum_sub_distrib,
    sum_const, nsmul_eq_mul, he]
  ring

theorem quadrupleJointDefect_sum_abs_le {k : ℕ} (hk : k ≤ 512)
    (T : Finset (Candidate k))
    (hout : ∀ z ∈ T, ∀ j, -1664 ≤ z.1 j ∧ z.1 j ≤ 1664) :
    ∑ s ∈ quadrupleInputLabels T, |quadrupleJointDefect hk T s| ≤
      ∑ e ∈ distinctInputQuadruples T,
        |rankWeight (fun i ↦ rawAffinePoint (e i).val) - 1/(3329 : ℝ)^1600| := by
  have he : ∀ s ∈ quadrupleInputLabels T, Function.Injective s := by
    intro s hs
    obtain ⟨e,he,rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp he).2
  calc
    _ = ∑ s ∈ quadrupleInputLabels T,
        |∑ e ∈ (distinctInputQuadruples T).filter (fun e ↦ (fun i ↦ (e i).val.2) = s),
          (rankWeight (fun i ↦ rawAffinePoint (e i).val) - 1/(3329 : ℝ)^1600)| := by
      apply sum_congr rfl
      intro s hs
      rw [quadrupleJointDefect_eq_grouped_rank_error hk T hout s (he s hs)]
    _ ≤ _ := sum_abs_grouped_le _ _ _

end SigabaNeo.Wall1.RawPrefixOccupancy
namespace SigabaNeo.Wall1.SlackMomentCertificate
open RawPrefixOccupancy CenteredPrefixOccupancy
open scoped Classical

theorem slack_quadrupleJointDefect_mass_le_numeric :
    ∑ s ∈ quadrupleInputLabels (centeredBall 119 slackRadius),
      |quadrupleJointDefect (by decide : 119 ≤ 512) (centeredBall 119 slackRadius) s| ≤
        (6 : ℝ)/10^27 := by
  exact (quadrupleJointDefect_sum_abs_le (by decide : 119 ≤ 512) _
    (fun z hz ↦ ((mem_centeredBall slackRadius z).mp hz).1)).trans
      slackQuadrupleAbsoluteRankError_le_numeric

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_quadrupleJointDefect_mass_le_numeric
