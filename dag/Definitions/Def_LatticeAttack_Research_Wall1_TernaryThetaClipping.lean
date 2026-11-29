import Definitions.Def_LatticeAttack_Research_Wall1_ThetaElementaryBounds

set_option autoImplicit true

/-! Compact reduction and exact constants for a ternary theta-profile bound. -/
namespace SigabaNeo.Wall1

/-- Coordinate lower bounds allow clipping all three energies at sixteen without
losing the determinant lower bound. -/
theorem ternary_clipped_product_ge {x y z : ℝ}
    (hx : 4 ≤ x) (hy : 2 ≤ y) (hz : 1 ≤ z) (hp : 32 ≤ x*y*z) :
    32 ≤ min x 16 * min y 16 * min z 16 := by
  have hx' : 4 ≤ min x 16 := le_min hx (by norm_num)
  have hy' : 2 ≤ min y 16 := le_min hy (by norm_num)
  have hz' : 1 ≤ min z 16 := le_min hz (by norm_num)
  by_cases hxx : x ≤ 16
  · rw [min_eq_left hxx]
    by_cases hyy : y ≤ 16
    · rw [min_eq_left hyy]
      by_cases hzz : z ≤ 16
      · simpa only [min_eq_left hzz] using hp
      · rw [min_eq_right (le_of_not_ge hzz)]
        have h : (4 : ℝ)*2*16 ≤ x*y*16 := by gcongr
        linarith
    · rw [min_eq_right (le_of_not_ge hyy)]
      have h : (4 : ℝ)*16*1 ≤ x*16*min z 16 := by gcongr
      linarith
  · rw [min_eq_right (le_of_not_ge hxx)]
    calc
      (32 : ℝ) = 16*2*1 := by norm_num
      _ ≤ 16 * min y 16 * min z 16 := by gcongr

/-- Rational exponential and square-root budget for the proposed theta upper bound.
The analytic use of these constants is a separate obligation. -/
theorem ternary_theta_numeric_budget :
    let t : ℚ := (3/8)^11
    (((22/7 : ℚ)/(101/2000))^3 / 32) * (1+2*t/(1-t^3))^6 < 87^2 := by
  decide +kernel

end SigabaNeo.Wall1
#print axioms SigabaNeo.Wall1.ternary_clipped_product_ge
#print axioms SigabaNeo.Wall1.ternary_theta_numeric_budget
