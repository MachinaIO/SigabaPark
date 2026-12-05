import Definitions.Def_Foundations_OPRFDHSenderTape

namespace Foundations.OPRFDHSenderTape
open SigabaNeo Cslib DLog DHM DHM.DHImpl SigabaNeo.Tape

theorem sender_uniform (P : ZpParams) : (sender P).cost ≤ costC*(P.width+1)^4 := by sorry

end Foundations.OPRFDHSenderTape
