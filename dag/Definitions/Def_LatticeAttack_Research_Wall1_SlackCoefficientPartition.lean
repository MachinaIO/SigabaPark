import Definitions.Def_LatticeAttack_Research_Wall1_AffineCoefficientPartition
import Definitions.Def_LatticeAttack_Research_Wall1_SlackDistinctRowCoordinates

set_option autoImplicit true

/-! Actual distinct slack tuples lie in fixed-coefficient coordinate families. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset RawPrefixOccupancy CenteredPrefixOccupancy AffineGraphMoments
open AffineCoefficientPartition
open scoped Classical

/-- Every actual rank-r tuple has a distinct normalized coefficient matrix valid in all
519 input and output coordinates simultaneously. -/
theorem slack_rank_exists_reconstruction {h r : ℕ}
    (e : OrderedFiberTuples.orderedTuples (centeredBall 119 slackRadius) h)
    (he : e ∈ slackRankFamily h r) :
    ∃ a : Fin r ↪ Fin h, ∃ c : Fin h → Fin r → ZMod 3329,
      Function.Injective c ∧ (∀ i, ∑ j, c i j = 1) ∧
      (∀ j, c (a j) = Pi.single j 1) ∧ reconstructs a c e := by
  obtain ⟨a, c, hi, hn, hb, hc, ho⟩ := slack_rank_distinct_coordinates e he
  refine ⟨a, c, hi, hn, hb, ?_⟩
  intro l i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) l
  · simpa only [rawFullVector, Fin.append_left, rawAffinePoint, QaryMembership.reduce]
      using (ho i j).symm
  · have hj := congrFun (hc i) j.succ
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
      AffineGraphMoments.inputRows, AffineGraphMoments.augmented, Fin.cons_succ,
      rawAffinePoint, QaryMembership.reduce, rawFullVector, Fin.append_right] using hj.symm

/-- The fixed-encoding portion of the actual rank family is bounded by its scalar partition. -/
theorem slack_fixed_encoding_card_le {h r : ℕ} (β : ℝ) (hβ : 0 ≤ β)
    (a : Fin r ↪ Fin h) (c : Fin h → Fin r → ZMod 3329) :
    (((slackRankFamily h r).filter (reconstructs a c)).card : ℝ) ≤
      Real.exp (h*β*slackRadius^2) * (partition a c β)^519 := by
  exact fixed_coefficient_card_le slackRadius β hβ _ a c
    (fun _ he ↦ (mem_filter.mp he).2)

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_rank_exists_reconstruction
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_fixed_encoding_card_le
