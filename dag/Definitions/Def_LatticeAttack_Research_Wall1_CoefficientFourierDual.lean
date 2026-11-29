import Definitions.Def_LatticeAttack_Research_Wall1_HigherFourierRelation

/-! Finite Fourier duality for an arbitrary coefficient matrix. -/
set_option autoImplicit false
noncomputable section
namespace SigabaNeo.Wall1.FiniteFourierRelation
open Finset AddChar
open scoped Classical
variable {q h r : ℕ} [NeZero q]

/-- Orthogonality for a vector of frequencies, including the zero-dimensional case. -/
theorem vector_character_orthogonality (d : Fin r → ZMod q) :
    (∑ x : Fin r → ZMod q, ZMod.stdAddChar (∑ j, x j * d j)) =
      if (∀ j, d j = 0) then (q : ℂ)^r else 0 := by
  simp_rw [character_sum]
  rw [← Fintype.prod_sum (fun (j : Fin r) (t : ZMod q) ↦ ZMod.stdAddChar (t*d j))]
  simp_rw [orthogonality]
  by_cases hd : ∀ j, d j = 0
  · simp [hd]
  · rw [if_neg hd]
    obtain ⟨j,hj⟩ := not_forall.mp hd
    exact prod_eq_zero (mem_univ j) (if_neg hj)

/-- Summing characters over generated codewords selects exactly the modular dual equations. -/
theorem coefficient_character_orthogonality
    (c : Fin h → Fin r → ZMod q) (w : Fin h → ZMod q) :
    (∑ x : Fin r → ZMod q, ZMod.stdAddChar (∑ i, w i * (∑ j, c i j * x j))) =
      if (∀ j, ∑ i, w i * c i j = 0) then (q : ℂ)^r else 0 := by
  have he (x : Fin r → ZMod q) :
      (∑ i, w i * (∑ j, c i j * x j)) = ∑ j, x j * (∑ i, w i * c i j) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [he]
  exact vector_character_orthogonality _

/-- Exact finite Fourier code duality, with the factor q^r explicit.
The generated words are indexed by their r input coordinates. -/
theorem coefficient_transform_product_sum
    (c : Fin h → Fin r → ZMod q) (f : ZMod q → ℂ) :
    (∑ x : Fin r → ZMod q, ∏ i, transform f (∑ j, c i j * x j)) =
      (q : ℂ)^r * ∑ w : Fin h → ZMod q,
        if (∀ j, ∑ i, w i * c i j = 0) then ∏ i, f (w i) else 0 := by
  have he (x : Fin r → ZMod q) :
      (∏ i, transform f (∑ j, c i j * x j)) =
        ∑ w : Fin h → ZMod q,
          ZMod.stdAddChar (∑ i, w i * (∑ j, c i j * x j)) * ∏ i, f (w i) := by
    simp only [transform, Fintype.prod_sum]
    apply sum_congr rfl
    intro w _
    rw [prod_mul_distrib, character_sum]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [mul_comm]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← sum_mul, coefficient_character_orthogonality]
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  split_ifs <;> simp

end SigabaNeo.Wall1.FiniteFourierRelation
#print axioms SigabaNeo.Wall1.FiniteFourierRelation.coefficient_character_orthogonality
#print axioms SigabaNeo.Wall1.FiniteFourierRelation.coefficient_transform_product_sum
