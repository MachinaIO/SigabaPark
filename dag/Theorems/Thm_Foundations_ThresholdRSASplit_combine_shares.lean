import Definitions.Def_Foundations_Impl_ThresholdRSASplit

open Foundations.ThresholdRSASplit

theorem Foundations.ThresholdRSASplit.combine_shares {n : ℕ} (c : (ZMod n)ˣ) (d r : ℤ) :
    combine (partialPower c r) (partialPower c (r - d)) = c ^ d := by
  sorry
