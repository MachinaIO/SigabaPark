import Definitions.Def_Foundations_OPRFDHSenderView

namespace Foundations.OPRFDHSenderView
open OPRFDHTranscript Cslib.Probability.PMF
variable {F V : Type} [Field F] [DecidableEq F] [Fintype F] [Fintype Fˣ]

theorem secondSender_joint (a k : F) (respond : F → PMF (V × F)) : run a k respond = ideal a k respond := by sorry

end Foundations.OPRFDHSenderView
