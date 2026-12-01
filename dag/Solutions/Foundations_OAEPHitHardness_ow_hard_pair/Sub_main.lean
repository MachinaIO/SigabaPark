import Definitions.Def_Foundations_OAEPHitHardness

namespace Foundations.OAEPHitHardness
open SigabaNeo Cslib ROM OAEPGuardedGame MerkleBounds
open scoped NNReal


theorem _root_.solution (p : ℕ → ROM.Params) (D : ℕ → Trapdoor) (A : ℕ → Machine 1)
    (widths : poly (fun n => (p n).maxInput+(p n).outLen)) (clock : poly (fun n => (A n).cost))
    (hard : ∀ B : ℕ → Machine,poly (fun n => (B n).cost) → Crypto.Negligible
      (fun n => Real.toNNReal (TDF.owAdv (D n).t (D n).impl (B n)))) :
    Crypto.Negligible (fun n => Real.toNNReal (prob (OAEPPairHit.game (p n) (D n) (A n))
      (fun z => OAEPPairHit.represented z.1 z.2))) := by
  exact plus p D A widths clock hard

end Foundations.OAEPHitHardness
