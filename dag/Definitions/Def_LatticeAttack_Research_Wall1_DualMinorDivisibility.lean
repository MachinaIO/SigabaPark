import Definitions.Def_LatticeAttack_Research_Wall1_SlackCoefficientCover

set_option autoImplicit true

/-! Uniform modular divisibility of four-dimensional dual minors. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Finset Matrix
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- Unit basis rows give the coefficient matrix its full column rank. -/
theorem coefficient_rank_four (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4) :
    Matrix.rank p.2 = 4 := by
  have hb := (mem_filter.mp hp).2.2.2
  have hid : Matrix.submatrix p.2 p.1 id = 1 := by
    ext i j
    change p.2 (p.1 i) j = (1 : Matrix (Fin 4) (Fin 4) (ZMod 3329)) i j
    rw [hb i]
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  have hlo := rank_submatrix_le (p.2 : Matrix (Fin 7) (Fin 4) (ZMod 3329)) p.1 id
  rw [hid, rank_one] at hlo
  have hhi := rank_le_card_width (p.2 : Matrix (Fin 7) (Fin 4) (ZMod 3329))
  simpa only [Fintype.card_fin] using le_antisymm hhi hlo

/-- Every four-by-four coordinate minor of four dual integer vectors is divisible by q. -/
theorem dual_four_minor_dvd (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (W : Matrix (Fin 4) (Fin 7) ℤ)
    (hW : ∀ i j, ∑ k, (W i k : ZMod 3329) * p.2 k j = 0)
    (columns : Fin 4 → Fin 7) : (3329 : ℤ) ∣ (W.submatrix id columns).det := by
  let A : Matrix (Fin 4) (Fin 7) (ZMod 3329) := W.map (fun x ↦ (x : ZMod 3329))
  let C : Matrix (Fin 7) (Fin 4) (ZMod 3329) := p.2
  have hz : A * C = 0 := by ext i j; exact hW i j
  have hr := rank_add_rank_le_card_of_mul_eq_zero hz
  change A.rank + Matrix.rank p.2 ≤ Fintype.card (Fin 7) at hr
  rw [coefficient_rank_four p hp] at hr
  have hm := rank_submatrix_le A id columns
  have hd : (A.submatrix id columns).det = 0 := by
    by_contra hn
    have hh := rank_of_det_ne_zero hn
    rw [hh] at hm
    norm_num only [Fintype.card_fin] at hr hm
    omega
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3329).mp
  rw [Int.cast_det]
  exact hd

/-- A nonzero minor carries squared size at least q^2. -/
theorem nonzero_dual_minor_sq_lower (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (W : Matrix (Fin 4) (Fin 7) ℤ)
    (hW : ∀ i j, ∑ k, (W i k : ZMod 3329) * p.2 k j = 0)
    (columns : Fin 4 → Fin 7) (hn : (W.submatrix id columns).det ≠ 0) :
    (3329 : ℤ)^2 ≤ (W.submatrix id columns).det^2 := by
  obtain ⟨k,hk⟩ := dual_four_minor_dvd p hp W hW columns
  have hkn : k ≠ 0 := by intro hz; simp [hz] at hk; exact hn hk
  have hk2 : 1 ≤ k^2 := by rcases (show k ≤ -1 ∨ 1 ≤ k by omega) with h | h <;> nlinarith
  rw [hk, mul_pow]
  nlinarith

/-- The determinant budget supplied by four row energies at most 57 is below q^2. -/
theorem dual_minor_eq_zero_of_budget (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (W : Matrix (Fin 4) (Fin 7) ℤ)
    (hW : ∀ i j, ∑ k, (W i k : ZMod 3329) * p.2 k j = 0)
    (columns : Fin 4 → Fin 7)
    (hsmall : (W.submatrix id columns).det^2 ≤ (57 : ℤ)^4) :
    (W.submatrix id columns).det = 0 := by
  by_contra hn
  have h := nonzero_dual_minor_sq_lower p hp W hW columns hn
  norm_num at hsmall h
  omega

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_four_minor_dvd
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.nonzero_dual_minor_sq_lower

#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_minor_eq_zero_of_budget
