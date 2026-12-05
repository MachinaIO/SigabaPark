import Definitions.Def_Foundations_OAEPChallengeGames

namespace Foundations.OAEPChallengeGames
open Cslib Cslib.Probability SigabaNeo ROM OAEPGuardedGame OAEPPlusROM
open scoped ENNReal


theorem _root_.solution (w : Widths) (D : Trapdoor) (A : Machine 3) (b : Bool) :
    CloseTo (OAEPPlusROM.game w D A b) (plus w D A b)
      (A.time*((3*A.time:ℕ)*((1/2^w.seed:ℝ≥0∞)+1/2^(w.msg+w.tag)))) := by
  exact plus_hop w D A b

end Foundations.OAEPChallengeGames
