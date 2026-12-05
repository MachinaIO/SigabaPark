import Definitions.Def_Foundations_OAEPPadScript

namespace Foundations.OAEPPadScript
open Cslib Cslib.Probability Cslib.Interactive SigabaNeo ROM
open scoped ENNReal


theorem _root_.solution {α β n} (p : ROM.Params) (S : Script α n) (st : ROM.State)
    (next : α × ROM.State → PMF β) :
    CloseTo ((honest p S st).bind next)
      ((draw p n).bind fun coins => next (exec true p S coins st))
      ((draw p n).toOuterMeasure {coins | ¬clearPath p S coins st}) := by
  exact coupled p S st next

end Foundations.OAEPPadScript
