import Definitions.Def_LatticeAttack_Research_Wall1_FullSupportCircuitRelation

set_option autoImplicit true

/-! Full-support affine relations and their transport to compatible output coordinates. -/
noncomputable section
namespace SigabaNeo.Wall1.AffineGraphMoments
open Finset Matrix
open scoped Classical
variable {q m n : ℕ} [Fact q.Prime]

/-- An augmented input dependence has coefficient sum zero and holds in all input coordinates. -/
lemma augmented_relation_coordinates (z : Fin 4 → Point m n q) (c : Fin 4 → ZMod q)
    (hs : (∑ i, c i • (inputRows z).row i) = 0) :
    (∑ i, c i) = 0 ∧ ∀ j, (∑ i, c i * (z i).2 j) = 0 := by
  constructor
  · have h := congrFun hs 0
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inputRows, Matrix.row,
      augmented, Fin.cons_zero, mul_one, Pi.zero_apply] using h
  · intro j
    have h := congrFun hs j.succ
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inputRows, Matrix.row,
      augmented, Fin.cons_succ, Pi.zero_apply] using h

/-- Every compatible output column inherits an arbitrary input row dependence. -/
lemma compatible_output_relation (z : Fin 4 → Point m n q) (c : Fin 4 → ZMod q)
    (hs : (∑ i, c i • (inputRows z).row i) = 0)
    (hc : ∀ j, outputRows z j ∈ LinearMap.range (inputRows z).mulVecLin) :
    ∀ j, (∑ i, c i * (z i).1 j) = 0 := by
  intro j
  obtain ⟨v, hv⟩ := hc j
  calc
    _ = (∑ i, c i • (inputRows z).row i) ⬝ᵥ v := by
      rw [sum_dotProduct]
      apply sum_congr rfl
      intro i _
      rw [smul_dotProduct, smul_eq_mul]
      have hi := congrFun hv i
      exact congrArg (fun t ↦ c i * t) hi.symm
    _ = 0 := by rw [hs]; simp

/-- A four-circuit admits a full-support relation, normalized at its fourth point,
which simultaneously annihilates its inputs and compatible outputs. -/
theorem four_circuit_normalized_relation (z : Fin 4 → Point m n q)
    (hr : (inputRows z).rank = 3)
    (hdel : ∀ j : Fin 4, ((inputRows z).submatrix j.succAbove id).rank = 3)
    (hc : ∀ j, outputRows z j ∈ LinearMap.range (inputRows z).mulVecLin) :
    ∃ c : Fin 4 → ZMod q, c 3 = 1 ∧ (∀ i, c i ≠ 0) ∧ (∑ i, c i) = 0 ∧
      (∀ j, (∑ i, c i * (z i).2 j) = 0) ∧
      (∀ j, (∑ i, c i * (z i).1 j) = 0) := by
  obtain ⟨c, hlast, hne, hs⟩ := FullSupportCircuitRelation.exists_normalized_relation
    (inputRows z) (by omega) hdel 3
  have hi := augmented_relation_coordinates z c hs
  exact ⟨c, hlast, hne, hi.1, hi.2, compatible_output_relation z c hs hc⟩

end SigabaNeo.Wall1.AffineGraphMoments
#print axioms SigabaNeo.Wall1.AffineGraphMoments.four_circuit_normalized_relation
