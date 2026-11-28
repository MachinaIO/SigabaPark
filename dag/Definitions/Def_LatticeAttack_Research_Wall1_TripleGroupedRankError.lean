import Definitions.Def_LatticeAttack_Research_Wall1_SlackTripleAbsoluteRankError

set_option autoImplicit true

/-! Grouping candidate rank errors by ordered input tuples is an L1 contraction. -/
noncomputable section
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset OrderedFiberTuples
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

theorem sum_abs_grouped_le {α β : Type*} [DecidableEq β]
    (S : Finset α) (g : α → β) (f : α → ℝ) :
    ∑ b ∈ S.image g, |∑ a ∈ S.filter (fun a ↦ g a = b), f a| ≤
      ∑ a ∈ S, |f a| := by
  apply (sum_le_sum (fun b _ ↦ abs_sum_le_sum_abs _ _)).trans_eq
  exact sum_fiberwise_of_maps_to (fun a ha ↦ mem_image.mpr ⟨a, ha, rfl⟩) _

/-- Ordered input labels represented among the distinct-input candidate triples. -/
def tripleInputLabels {k : ℕ} (T : Finset (Candidate k)) :
    Finset (Fin 3 → Fin k → ℤ) :=
  (distinctInputTriples T).image (fun e i ↦ (e i).val.2)

/-- Signed candidate rank error aggregated over one ordered input tuple. -/
def groupedTripleRankError {k : ℕ} (T : Finset (Candidate k))
    (s : Fin 3 → Fin k → ℤ) : ℝ :=
  ∑ e ∈ (distinctInputTriples T).filter (fun e ↦ (fun i ↦ (e i).val.2) = s),
    (AffineGraphMoments.rankWeight (fun i ↦ rawAffinePoint (e i).val) -
      1 / (3329 : ℝ)^1200)

theorem groupedTripleRankError_eq {k : ℕ} (T : Finset (Candidate k))
    (s : Fin 3 → Fin k → ℤ) :
    groupedTripleRankError T s =
      (∑ e ∈ (distinctInputTriples T).filter (fun e ↦ (fun i ↦ (e i).val.2) = s),
        AffineGraphMoments.rankWeight (fun i ↦ rawAffinePoint (e i).val)) -
      (((distinctInputTriples T).filter (fun e ↦ (fun i ↦ (e i).val.2) = s)).card : ℝ) /
        (3329 : ℝ)^1200 := by
  unfold groupedTripleRankError
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

theorem groupedTripleRankError_zero_of_not_mem {k : ℕ} (T : Finset (Candidate k))
    (s : Fin 3 → Fin k → ℤ) (hs : s ∉ tripleInputLabels T) :
    groupedTripleRankError T s = 0 := by
  apply sum_eq_zero
  intro e he
  have hm := mem_filter.mp he
  exact (hs (mem_image.mpr ⟨e, hm.1, hm.2⟩)).elim

theorem groupedTripleRankError_sum_abs_le {k : ℕ} (T : Finset (Candidate k)) :
    ∑ s ∈ tripleInputLabels T, |groupedTripleRankError T s| ≤
      ∑ e ∈ distinctInputTriples T,
        |AffineGraphMoments.rankWeight (fun i ↦ rawAffinePoint (e i).val) -
          1 / (3329 : ℝ)^1200| := by
  exact sum_abs_grouped_le _ _ _

theorem tripleInputLabels_injective {k : ℕ} (T : Finset (Candidate k))
    (s : Fin 3 → Fin k → ℤ) (hs : s ∈ tripleInputLabels T) : Function.Injective s := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hs
  exact (mem_filter.mp he).2

theorem tripleInputLabels_centered {k : ℕ} (T : Finset (Candidate k))
    (hT : ∀ z ∈ T, ∀ j, -1664 ≤ z.2 j ∧ z.2 j ≤ 1664)
    (s : Fin 3 → Fin k → ℤ) (hs : s ∈ tripleInputLabels T) :
    ∀ i j, -1664 ≤ s i j ∧ s i j ≤ 1664 := by
  obtain ⟨e, _, rfl⟩ := mem_image.mp hs
  exact fun i j ↦ hT _ (e i).property j

end SigabaNeo.Wall1.RawPrefixOccupancy

namespace SigabaNeo.Wall1.SlackMomentCertificate
open RawPrefixOccupancy CenteredPrefixOccupancy

theorem slack_groupedTripleRankError_sum_abs_le_numeric :
    ∑ s ∈ tripleInputLabels (centeredBall 119 slackRadius),
      |groupedTripleRankError (centeredBall 119 slackRadius) s| ≤ (2 : ℝ)/10^30 :=
  (groupedTripleRankError_sum_abs_le _).trans slackTripleAbsoluteRankError_le_numeric

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_groupedTripleRankError_sum_abs_le_numeric
