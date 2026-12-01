import Definitions.Def_Foundations_OPRFDHSenderView

open Foundations Foundations.OPRFDHSenderView
open OPRFDHTranscript Cslib.Probability.PMF
variable {F V : Type} [Field F] [DecidableEq F] [Fintype F] [Fintype Fˣ]

theorem solution (a k : F) (respond : F → PMF (V × F)) : run a k respond = ideal a k respond := by
  exact Foundations.OPRFDHSenderView.joint a k respond
