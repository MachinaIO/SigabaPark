import Definitions.Def_Foundations_CBCSharpSmooth

open Foundations
open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal
open Foundations.CBCSharpSmooth

theorem Foundations.CBCSharpSmooth.half_square (n q ℓ : ℕ) :
    CBCSmooth n q ℓ ((q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n)) := by
  sorry
