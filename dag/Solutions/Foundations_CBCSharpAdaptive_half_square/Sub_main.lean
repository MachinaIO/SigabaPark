import Definitions.Def_Foundations_CBCSharpAdaptive

open Foundations
open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal
open Foundations.CBCSharpAdaptive

theorem solution (n q ℓ : ℕ)
    (D : PMF (OracleComp (CBCOracleSpec n ℓ) Bool))
    (hD : ∀ tree, D tree ≠ 0 → CBCAdmissible q tree) :
    |cbcRealSuccess n ℓ D - cbcIdealSuccess n ℓ D| ≤
      (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) := by
  exact Foundations.CBCSharpAdaptive.adaptive n q ℓ D hD
