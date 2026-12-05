import Definitions.Def_Foundations_OAEPPairHit

namespace Foundations.OAEPPairHit
open SigabaNeo Cslib ROM OAEPGuardedGame OAEPCacheAddress
open scoped ENNReal


theorem _root_.solution : ∃ K d : ℕ,∀ (p : ROM.Params) (D : Trapdoor) (A : Machine 1),
    ∃ B : Machine,B.cost≤K*(1+p.maxInput+p.outLen+A.cost)^d ∧
      prob (game p D A) (fun z => represented z.1 z.2)≤((A.time+1:ℕ):ℝ)^2*TDF.owAdv D.t D.impl B := by
  exact uniform

end Foundations.OAEPPairHit
