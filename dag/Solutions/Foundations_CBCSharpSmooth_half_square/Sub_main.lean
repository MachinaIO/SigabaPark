import Definitions.Def_Foundations_CBCSharpSmooth

open Foundations
open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal
open Foundations.CBCSharpSmooth

theorem solution (n q ℓ : ℕ) :
    CBCSmooth n q ℓ ((q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n)) := by
  exact Foundations.CBCSharpSmooth.smooth n q ℓ
