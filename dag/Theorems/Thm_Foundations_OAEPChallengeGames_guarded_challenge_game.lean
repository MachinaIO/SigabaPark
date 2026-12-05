import Definitions.Def_Foundations_OAEPChallengeGames

namespace Foundations.OAEPChallengeGames
open Cslib Cslib.Probability SigabaNeo ROM OAEPGuardedGame OAEPPlusROM
open scoped ENNReal


theorem guarded_challenge_game (f : Format) (T : Trapdoor) (A : Machine 3) (b : Bool) :
    CloseTo (OAEPGuardedGame.game f T A b) (guarded f T A b)
      (A.time*((3*A.time:ℕ)*((1/2^f.h:ℝ≥0∞)+1/2^f.z))) := by
  sorry

end Foundations.OAEPChallengeGames
