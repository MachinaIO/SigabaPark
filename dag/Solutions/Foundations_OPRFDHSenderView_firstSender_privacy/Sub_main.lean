import Definitions.Def_Foundations_OPRFDHFirstPrivacy

open Foundations Foundations.OPRFDHSenderView
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal
variable {F X V : Type} [Field F] [Fintype F] [Fintype Fˣ] [Fintype X] [DecidableEq X]

theorem solution (x : X) (respond : (X → F) → F → PMF V) :
    CloseTo (firstReal x respond) (firstSim respond) (Fintype.card F : ℝ≥0∞)⁻¹ := by
  exact Foundations.OPRFDHSenderView.first_privacy x respond
