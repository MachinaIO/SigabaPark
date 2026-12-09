import Definitions.Def_Foundations_OPRFDHSenderTape

open Foundations Foundations.OPRFDHSenderTape
open SigabaNeo Cslib DLog DHM DHM.DHImpl SigabaNeo.Tape

theorem solution (P : ZpParams) : (sender P).cost ≤ costC*(P.width+1)^4 := by
  exact Foundations.OPRFDHSenderTape.cost P
