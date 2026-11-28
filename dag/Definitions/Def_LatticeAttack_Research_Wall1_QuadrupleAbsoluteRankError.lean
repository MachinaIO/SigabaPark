import Definitions.Def_LatticeAttack_Research_Wall1_AffineQuadrupleRank

set_option autoImplicit true

/-! Absolute quadruple rank error without signed cancellation. -/
noncomputable section
namespace SigabaNeo.Wall1.AffineGraphMoments
open Finset
open scoped Classical
variable {q m n : ℕ} [Fact q.Prime]

theorem rankWeight_quadruple_abs_error (z : Fin 4 → Point m n q)
    (hne : (z 0).2 ≠ (z 1).2) :
    |rankWeight z - 1/(q : ℝ)^(4*m)| ≤
      (if (inputRows z).rank = 2 then 1/(q : ℝ)^(4*m) else 0) +
      (if (inputRows z).rank = 3 then 1/(q : ℝ)^(4*m) else 0) +
      (if (inputRows z).rank = 3 ∧
        ∀ i, outputRows z i ∈ LinearMap.range (inputRows z).mulVecLin
        then 1/(q : ℝ)^(3*m) else 0) +
      (if (inputRows z).rank = 2 ∧
        ∀ i, outputRows z i ∈ LinearMap.range (inputRows z).mulVecLin
        then 1/(q : ℝ)^(2*m) else 0) := by
  have he : rankWeight z - 1/(q : ℝ)^(4*m) =
      -(if (inputRows z).rank = 2 then 1/(q : ℝ)^(4*m) else 0) -
      (if (inputRows z).rank = 3 then 1/(q : ℝ)^(4*m) else 0) +
      (if (inputRows z).rank = 3 ∧
        ∀ i, outputRows z i ∈ LinearMap.range (inputRows z).mulVecLin
        then 1/(q : ℝ)^(3*m) else 0) +
      (if (inputRows z).rank = 2 ∧
        ∀ i, outputRows z i ∈ LinearMap.range (inputRows z).mulVecLin
        then 1/(q : ℝ)^(2*m) else 0) := by
    rw [rankWeight_quadruple_cases z hne]
    split_ifs <;> simp_all <;> ring
  rw [he, abs_le]
  have hn (P : Prop) [Decidable P] (r : ℕ) :
      0 ≤ (if P then 1/(q : ℝ)^r else 0) := by split_ifs <;> positivity
  constructor <;> linarith [hn ((inputRows z).rank = 2) (4*m),
    hn ((inputRows z).rank = 3) (4*m),
    hn ((inputRows z).rank = 3 ∧ ∀ i,
      outputRows z i ∈ LinearMap.range (inputRows z).mulVecLin) (3*m),
    hn ((inputRows z).rank = 2 ∧ ∀ i,
      outputRows z i ∈ LinearMap.range (inputRows z).mulVecLin) (2*m)]

theorem sum_rankWeight_quadruple_abs_error {α : Type*} (S : Finset α)
    (z : α → Fin 4 → Point m n q)
    (hne : ∀ e ∈ S, (z e 0).2 ≠ (z e 1).2) :
    ∑ e ∈ S, |rankWeight (z e) - 1/(q : ℝ)^(4*m)| ≤
      ((rankQuadruples S z 2).card : ℝ)/(q : ℝ)^(4*m) +
      (rankQuadruples S z 3).card/(q : ℝ)^(4*m) +
      (compatibleRankQuadruples S z 3).card/(q : ℝ)^(3*m) +
      (compatibleRankQuadruples S z 2).card/(q : ℝ)^(2*m) := by
  apply (sum_le_sum (fun e he ↦ rankWeight_quadruple_abs_error (z e) (hne e he))).trans_eq
  simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const,
    nsmul_eq_mul, rankQuadruples, compatibleRankQuadruples]
  ring

end SigabaNeo.Wall1.AffineGraphMoments
#print axioms SigabaNeo.Wall1.AffineGraphMoments.sum_rankWeight_quadruple_abs_error
