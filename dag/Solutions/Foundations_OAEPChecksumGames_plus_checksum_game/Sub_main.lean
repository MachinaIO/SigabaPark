import Definitions.Def_Foundations_OAEPChecksumGames

namespace Foundations.OAEPChecksumGames
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPGuardedGame OAEPPlusROM
open scoped ENNReal


theorem _root_.solution (w : Widths) (D : Trapdoor) (A : Machine 3) (b : Bool) :
    CloseTo (OAEPPlusROM.game w D A b) (plusGame w D A b) (A.time*((2:ℝ≥0∞)^w.tag)⁻¹) := by
  exact plus_hop w D A b

end Foundations.OAEPChecksumGames
