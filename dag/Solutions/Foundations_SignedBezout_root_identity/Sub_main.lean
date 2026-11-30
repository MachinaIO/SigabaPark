import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Group.Basic

theorem solution {G : Type} [CommGroup G] (e f : ℤ)
    (hc : e.gcd f = 1) (w y : G) (hw : w ^ e = y ^ f) :
    (y ^ Int.gcdA e f * w ^ Int.gcdB e f) ^ e = y := by
  have hbez := Int.gcd_eq_gcd_ab e f
  rw [hc] at hbez
  rw [mul_zpow, ← zpow_mul w, mul_comm (Int.gcdB _ _), zpow_mul w, hw,
    ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm (Int.gcdA _ _), ← hbez]
  simp
