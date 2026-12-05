import Definitions.Def_Foundations_SaltedPreprocessingROM

open Foundations.SaltedPreprocessingROM Cslib Cslib.Probability.PMF
open scoped ENNReal

theorem Foundations.SaltedPreprocessingROM.zeroQuery_floor {D S Y : Type} [Fintype D] [Fintype S] [Fintype Y] [Nonempty D] [Nonempty S] [Nonempty Y] [DecidableEq D] [DecidableEq S] [DecidableEq Y] (ell : ℕ) (off : (D × S → Y) → PMF (Fin ell → Bool)) (w : D) :
    (Fintype.card D : ℝ≥0∞)⁻¹ ≤ game ell off
      (fun _ _ _ => (pure w : ProbOracleComp (fun _ : D × S => Y) D)) true := by sorry
