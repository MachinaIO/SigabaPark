import Definitions.Def_LatticeAttack_Research_Wall1_CoefficientBasisPermutations

/-! Nonbasis rows supply multiple nonsingular single-row exchanges. -/
set_option autoImplicit false
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset Matrix
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- Normalization and distinct rows rule out support zero or one for a nonbasis row. -/
theorem nonbasis_row_support_ge_two {h r : ℕ} (p : CoefficientEncoding h r)
    (hp : p ∈ admissibleEncodings h r) (i : Fin h) (hi : i ∉ Set.range p.1) :
    2 ≤ (univ.filter (fun j ↦ p.2 i j ≠ 0)).card := by
  obtain ⟨hinj,hn,hb⟩ := (mem_filter.mp hp).2
  have hex : ∃ j, p.2 i j ≠ 0 := by
    by_contra H
    push_neg at H
    have he := hn i
    norm_num [H] at he
  obtain ⟨j,hj⟩ := hex
  by_contra H
  have hc : (univ.filter (fun j ↦ p.2 i j ≠ 0)).card ≤ 1 := by omega
  have hz (k : Fin r) (hk : k ≠ j) : p.2 i k = 0 := by
    by_contra hnz
    exact hk ((card_le_one.mp hc) k (mem_filter.mpr ⟨mem_univ _,hnz⟩)
      j (mem_filter.mpr ⟨mem_univ _,hj⟩))
  have hsum : (∑ k, p.2 i k) = p.2 i j :=
    sum_eq_single j (fun k _ hk ↦ hz k hk) (by simp)
  have hone : p.2 i j = 1 := hsum.symm.trans (hn i)
  have he : p.2 i = Pi.single j 1 := by
    funext k
    by_cases hk : k = j
    · subst k
      simpa using hone
    · simp [Pi.single_apply, hk, hz k hk]
  have hie : i = p.1 j := hinj (he.trans (hb j).symm)
  exact hi ⟨j,hie.symm⟩

/-- The determinant of a single row exchange in the identity is its pivot coefficient. -/
theorem coefficient_exchange_det {r : ℕ} (c : Fin r → ZMod 3329) (j : Fin r) :
    (Matrix.updateRow (1 : Matrix (Fin r) (Fin r) (ZMod 3329)) j c).det = c j := by
  have he : (∑ k : Fin r, c k • (1 : Matrix (Fin r) (Fin r) (ZMod 3329)) k) = c := by
    ext l
    simp [Matrix.one_apply, Pi.smul_apply, smul_eq_mul]
  have H := Matrix.det_updateRow_sum (1 : Matrix (Fin r) (Fin r) (ZMod 3329)) j c
  simpa [he] using H

/-- Each nonzero coefficient produces a nonsingular exchanged coefficient basis. -/
theorem coefficient_exchange_independent {r : ℕ} (c : Fin r → ZMod 3329)
    (j : Fin r) (hj : c j ≠ 0) :
    LinearIndependent (ZMod 3329)
      (Matrix.updateRow (1 : Matrix (Fin r) (Fin r) (ZMod 3329)) j c).row := by
  apply Matrix.linearIndependent_row_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [coefficient_exchange_det]
  exact isUnit_iff_ne_zero.mpr hj

/-- The exchanged identity matrix is exactly a row selection from the actual encoding. -/
theorem coefficient_selected_exchange {h r : ℕ} (p : CoefficientEncoding h r)
    (hp : p ∈ admissibleEncodings h r) (i : Fin h) (j : Fin r) :
    Matrix.submatrix p.2 (Function.update (fun k ↦ p.1 k) j i) id =
      Matrix.updateRow (1 : Matrix (Fin r) (Fin r) (ZMod 3329)) j (p.2 i) := by
  have hb := (mem_filter.mp hp).2.2.2
  ext k l
  by_cases hk : k = j
  · subst k
    simp [Matrix.submatrix]
  · simp [Matrix.submatrix, Matrix.updateRow, Function.update, hk, Ne.symm hk, hb,
      Pi.single_apply, Matrix.one_apply, eq_comm]

/-- Each nonzero pivot gives an actual full-rank row selection of the admissible matrix. -/
theorem coefficient_selected_exchange_rank {h r : ℕ} (p : CoefficientEncoding h r)
    (hp : p ∈ admissibleEncodings h r) (i : Fin h) (j : Fin r)
    (hj : p.2 i j ≠ 0) :
    (Matrix.submatrix p.2 (Function.update (fun k ↦ p.1 k) j i) id).rank = r := by
  rw [coefficient_selected_exchange p hp]
  have hd : (Matrix.updateRow (1 : Matrix (Fin r) (Fin r) (ZMod 3329)) j (p.2 i)).det ≠ 0 := by
    rwa [coefficient_exchange_det]
  simpa using Matrix.rank_of_det_ne_zero hd

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.nonbasis_row_support_ge_two
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.coefficient_exchange_independent

#print axioms SigabaNeo.Wall1.SlackMomentCertificate.coefficient_selected_exchange_rank
