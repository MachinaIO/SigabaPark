import Definitions.Def_LatticeAttack_Research_Wall1_DistinctAffineRowCoordinates
import Definitions.Def_LatticeAttack_Research_Wall1_SlackRankExtensionCount

set_option autoImplicit true

/-! Actual slack tuples admit a distinct affine coefficient encoding of both blocks. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset RawPrefixOccupancy CenteredPrefixOccupancy AffineGraphMoments
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- Distinct actual integer inputs remain distinct as augmented field rows. -/
theorem slack_distinct_input_rows_injective {h : ℕ}
    (e : OrderedFiberTuples.orderedTuples (centeredBall 119 slackRadius) h)
    (he : e ∈ slackDistinctInputTuples h) :
    Function.Injective (inputRows (fun i ↦ rawAffinePoint (e i).val)).row := by
  intro i j hij
  have hf : (rawAffinePoint (e i).val).2 = (rawAffinePoint (e j).val).2 := by
    funext l
    exact congrFun hij l.succ
  have hz := centered_reduce_injective _ _
    (((mem_centeredBall slackRadius (e i).val).mp (e i).property).2.1)
    (((mem_centeredBall slackRadius (e j).val).mp (e j).property).2.1) hf
  exact (mem_filter.mp he).2 hz

/-- The selected r inputs encode every input and output with the same distinct normalized rows.
No independence or distribution assumption is imposed on the actual tuple. -/
theorem slack_rank_distinct_coordinates {h r : ℕ}
    (e : OrderedFiberTuples.orderedTuples (centeredBall 119 slackRadius) h)
    (he : e ∈ slackRankFamily h r) :
    ∃ a : Fin r ↪ Fin h, ∃ c : Fin h → Fin r → ZMod 3329,
      Function.Injective c ∧ (∀ i, ∑ j, c i j = 1) ∧
      (∀ j, c (a j) = Pi.single j 1) ∧
      (∀ i, ∑ j, c i j •
          (inputRows (fun l ↦ rawAffinePoint (e l).val)).row (a j) =
        (inputRows (fun l ↦ rawAffinePoint (e l).val)).row i) ∧
      ∀ i l, ∑ j, c i j * (rawAffinePoint (e (a j)).val).1 l =
        (rawAffinePoint (e i).val).1 l := by
  obtain ⟨hd, hr, hout⟩ := mem_filter.mp he
  have hx := DistinctAffineRowCoordinates.exists_distinct_normalized_coordinates
    (inputRows (fun i ↦ rawAffinePoint (e i).val)) (fun _ ↦ rfl)
    (slack_distinct_input_rows_injective e hd)
  rw [hr] at hx
  obtain ⟨a, c, hi, hn, hb, hc⟩ := hx
  refine ⟨a, c, hi, hn, hb, hc, ?_⟩
  exact DistinctAffineRowCoordinates.compatible_output_coordinates
    (inputRows (fun i ↦ rawAffinePoint (e i).val))
    (fun i l ↦ (rawAffinePoint (e i).val).1 l) a c hc hout

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_rank_distinct_coordinates
