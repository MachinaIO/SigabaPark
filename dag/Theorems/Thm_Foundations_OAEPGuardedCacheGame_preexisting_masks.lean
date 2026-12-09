import Definitions.Def_Foundations_OAEPGuardedCacheGame

namespace Foundations.OAEPGuardedCacheGame
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPGuardedGame OAEPMaskingROM
open scoped ENNReal
open OAEPChallengeClients OAEPTableGrowth

theorem preexisting_masks (f : Format) (D : Trapdoor) (A : Machine 3) (b : Bool) :
    CloseTo (OAEPGuardedGame.game f D A b) (game f D A b) (A.time*loss f (3*A.time)) := by
  sorry
end Foundations.OAEPGuardedCacheGame
