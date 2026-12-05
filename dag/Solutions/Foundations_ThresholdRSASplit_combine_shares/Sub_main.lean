import Definitions.Def_Foundations_Impl_ThresholdRSASplit

open Foundations.ThresholdRSASplit

theorem solution {n : ℕ} (c : (ZMod n)ˣ) (d r : ℤ) :
    combine (partialPower c r) (partialPower c (r - d)) = c ^ d := by
  simp [combine, partialPower, div_eq_mul_inv, ← zpow_sub]
