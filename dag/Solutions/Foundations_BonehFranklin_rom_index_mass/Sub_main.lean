import Definitions.Def_Foundations_BonehFranklinGuessing

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.Guessing
open SigabaNeo Cslib ROM
open scoped ENNReal

theorem solution (Q : ℕ) (b : Bool) (D : PMF Trace) (t : Trace) :
    game Q b D (some t) =
      if (locate Q b t).isSome then D t * ((Q+1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  apply Foundations.BonehFranklin.Guessing.point_mass <;> assumption
