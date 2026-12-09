import Definitions.Def_Foundations_OAEPChecksumGames

namespace Foundations.OAEPChecksumGames
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPGuardedGame OAEPPlusROM
open scoped ENNReal


theorem plus_checksum_game (w : Widths) (D : Trapdoor) (A : Machine 3) (b : Bool) :
    CloseTo (OAEPPlusROM.game w D A b) (plusGame w D A b) (A.time*((2:ℝ≥0∞)^w.tag)⁻¹) := by
  sorry

end Foundations.OAEPChecksumGames
