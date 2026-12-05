import Definitions.Def_Foundations_OPRFDHFirstPrivacy

namespace Foundations.OPRFDHSenderView
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal
variable {F X V : Type} [Field F] [Fintype F] [Fintype Fˣ] [Fintype X] [DecidableEq X]

theorem firstSender_privacy (x : X) (respond : (X → F) → F → PMF V) :
    CloseTo (firstReal x respond) (firstSim respond) (Fintype.card F : ℝ≥0∞)⁻¹ := by sorry

end Foundations.OPRFDHSenderView
