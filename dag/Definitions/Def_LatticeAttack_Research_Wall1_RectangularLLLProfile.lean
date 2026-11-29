module

public import Definitions.Def_LatticeAttack_Reduction_LLL_Termination
import all Definitions.Def_LatticeAttack_Reduction_LLL_Bridge

set_option autoImplicit true

/-! Rectangular LLL profiles for three-dimensional sublattices of Euclidean space. -/
public noncomputable section
namespace SigabaNeo.LLL.Algorithm
open InnerProductSpace Submodule Module

/-- Rational orthogonal squared lengths agree with the real Gram--Schmidt lengths. -/
theorem normSq_real {n d : ℕ} (B : Rows n d) (i : Fin n) :
    (normSq B i : ℝ) = ‖gramSchmidt ℝ (realRows B) i‖^2 := by
  rw [normSq, norm_cast, starRow_cast]

/-- The adjacent half-energy inequality holds without the square-matrix restriction. -/
theorem reduced_half_step {n d : ℕ} (B : Rows n d) (hr : Reduced B)
    (i j : Fin n) (hij : i.val + 1 = j.val) :
    ‖gramSchmidt ℝ (realRows B) i‖^2 / 2 ≤
      ‖gramSchmidt ℝ (realRows B) j‖^2 := by
  have hs : |(mu B j i : ℝ)| ≤ 1/2 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (hr.1 j i (show i < j by omega))
  have hmu : (mu B j i : ℝ)^2 ≤ 1/4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg (mu B j i : ℝ)) hs 2
    norm_num only [sq_abs] at hh
    nlinarith
  have hl := hr.2 j i hij
  unfold lovasz at hl
  have hlr : (3/4 : ℝ)*(normSq B i : ℝ) ≤
      (normSq B j : ℝ) + (mu B j i : ℝ)^2 * (normSq B i : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hl
  rw [normSq_real, normSq_real] at hlr
  nlinarith [mul_nonneg (sub_nonneg.mpr hmu) (sq_nonneg ‖gramSchmidt ℝ (realRows B) i‖)]

/-- Norm minimum four propagates to the first three orthogonal energies 4, 2, 1. -/
theorem reduced_ternary_energy_floors {d : ℕ} (B : Rows 3 d) (hr : Reduced B)
    (h0 : 4 ≤ ‖realRows B 0‖^2) :
    4 ≤ ‖gramSchmidt ℝ (realRows B) 0‖^2 ∧
    2 ≤ ‖gramSchmidt ℝ (realRows B) 1‖^2 ∧
    1 ≤ ‖gramSchmidt ℝ (realRows B) 2‖^2 := by
  have hz : gramSchmidt ℝ (realRows B) 0 = realRows B 0 := by
    exact gramSchmidt_bot ℝ (realRows B)
  have h01 := reduced_half_step B hr 0 1 (by rfl)
  have h12 := reduced_half_step B hr 1 2 (by rfl)
  rw [hz] at h01 ⊢
  exact ⟨h0, by linarith, by linarith⟩

/-- Finite-fuel LLL gives a reduced rectangular basis with the same integer span
and preserves real independence. -/
theorem exists_reduced_rectangular {n d : ℕ} (B : Rows n d)
    (hZ : LinearIndependent ℤ B) (hR : LinearIndependent ℝ (realRows B)) :
    ∃ C : Rows n d, Reduced C ∧ lattice C = lattice B ∧
      span ℤ (Set.range (realRows C)) = span ℤ (Set.range (realRows B)) ∧
      LinearIndependent ℝ (realRows C) := by
  let fuel := fuelBound B
  let C := (run fuel B).rows
  have hn := run_normal_of_fuel fuel B hZ (le_refl _)
  have hs := run_real_span fuel B
  have hsR : span ℝ (Set.range (realRows C)) = span ℝ (Set.range (realRows B)) := by
    rw [← span_span_of_tower ℤ ℝ, hs, span_span_of_tower]
  refine ⟨C, run_reduced fuel B hn, run_lattice fuel B, hs, ?_⟩
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [Set.finrank, hsR]
  exact (finrank_span_eq_card hR).symm

end SigabaNeo.LLL.Algorithm
#print axioms SigabaNeo.LLL.Algorithm.reduced_ternary_energy_floors
#print axioms SigabaNeo.LLL.Algorithm.exists_reduced_rectangular
