import Definitions.Def_Foundations_OAEPGuardedCacheReply
namespace Foundations.OAEPGuardedCacheReply
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPGuardedGame OAEPMaskingROM
open OAEPGuardedCacheGame OAEPTDFPublicSearch
open scoped ENNReal
theorem adaptive_cache_reply (f : Format) (D : Trapdoor) (hc : TDF.Correct D.t D.impl) (dom : uniformDomain f D)
    (A : Machine 3) (b : Bool) :
    CloseTo (OAEPGuardedGame.game f D A b) (game f D A b) (A.time*loss f (3*A.time)) := by
  sorry
end Foundations.OAEPGuardedCacheReply
