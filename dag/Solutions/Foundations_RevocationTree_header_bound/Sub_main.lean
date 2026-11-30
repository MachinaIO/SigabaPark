import Definitions.Def_Foundations_RevocationTree

open Foundations.RevocationTree

theorem solution (h : ℕ) (f : Leaf h → Bool)
    (hr : 0 < revoked h f) :
    ((cover h f).length : ℝ) ≤ revoked h f * Real.logb 2 (2 ^ h / (revoked h f : ℝ)) := by
  have log2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have tangent (a r : ℝ) (ha : 0 < a) (hr' : 0 < r) :
      a * (Real.log r - (Real.log 2 + Real.log a)) ≤ r / 2 - a := by
    have t := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (div_pos hr' (mul_pos (by norm_num : (0:ℝ) < 2) ha))) ha.le
    rw [Real.log_div hr'.ne' (by positivity), Real.log_mul (by norm_num) ha.ne'] at t
    convert t using 1
    field_simp
  have bound (d : ℕ) (g : Leaf d → Bool) (hg : 0 < revoked d g) :
      ((cover d g).length : ℝ) * Real.log 2 ≤
        revoked d g * ((d : ℝ) * Real.log 2 - Real.log (revoked d g)) := by
    induction d with
    | zero =>
      cases hv : g () <;> simp_all [revoked, cover]
    | succ d ih =>
      let l := fun x : Leaf d => g (false,x)
      let r := fun x : Leaf d => g (true,x)
      have eqr : revoked (d+1) g = revoked d l + revoked d r := rfl
      have hn : revoked d l + revoked d r ≠ 0 := hg.ne'
      simp only [cover, ite_eq_right hn, List.length_append, List.length_map, eqr,
        Nat.cast_add, Nat.cast_succ]
      change (((cover d l).length : ℝ) + (cover d r).length) * _ ≤ _
      have cleanSize (k : ℕ) (u : Leaf k → Bool) (hu : revoked k u = 0) :
          (cover k u).length = 1 := by
        cases k with
        | zero => simp [cover, clean 0 u hu ()]
        | succ k => simp [cover, hu]
      by_cases hl : revoked d l = 0
      · have hr' : 0 < revoked d r := by omega
        have H := ih r hr'
        have one : (1 : ℝ) ≤ revoked d r := by exact_mod_cast hr'
        rw [cleanSize d l hl, hl]
        simp only [Nat.cast_one, Nat.cast_zero, zero_add]
        nlinarith [mul_nonneg (sub_nonneg.mpr one) log2pos.le]
      by_cases hr' : revoked d r = 0
      · have hl' : 0 < revoked d l := Nat.pos_of_ne_zero hl
        have H := ih l hl'
        have one : (1 : ℝ) ≤ revoked d l := by exact_mod_cast hl'
        rw [cleanSize d r hr', hr']
        simp only [Nat.cast_one, Nat.cast_zero, add_zero]
        nlinarith [mul_nonneg (sub_nonneg.mpr one) log2pos.le]
      have pl : (0 : ℝ) < revoked d l := by exact_mod_cast Nat.pos_of_ne_zero hl
      have pr : (0 : ℝ) < revoked d r := by exact_mod_cast Nat.pos_of_ne_zero hr'
      have tl := tangent _ _ pl (add_pos pl pr)
      have tr := tangent _ _ pr (add_pos pl pr)
      nlinarith [ih l (Nat.pos_of_ne_zero hl), ih r (Nat.pos_of_ne_zero hr')]
  rw [Real.logb, ← mul_div_assoc, le_div_iff₀ log2pos, Real.log_div (by positivity)
    (by exact_mod_cast hr.ne'), Real.log_pow]
  exact bound h f hr
