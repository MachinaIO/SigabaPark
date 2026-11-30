import Definitions.Def_Foundations_IDRepeatedCoins

open SigabaNeo Foundations Cslib Foundations.IDRepeatedHost
open scoped ENNReal

/-- Each successful execution contributes the dyadic probability of its first accepting slot. -/
theorem Foundations.IDRepeatedHost.native_finite_guess (r w : ℕ) (cap : r≤2^w) (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) :
    ((real r p I A).map (fun a => (winner a.2.2).isSome) true)*(2^w : ℝ≥0∞)⁻¹ ≤ guessed r w p I A true := by
  sorry
