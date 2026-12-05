import Definitions.Def_Foundations_OAEPOracleHardness

namespace Foundations.OAEPOracleHardness
open SigabaNeo Cslib ROM MerkleBounds
open scoped NNReal


theorem _root_.solution (f : ℕ → OAEPGuardedGame.Format) (T : ℕ → OAEPGuardedGame.Trapdoor)
    (hard : OAEPGuardedGame.partialHard f T) (h : ℕ → ROM.Params)
    (hh : OAEPGuardedGame.poly (fun n => (h n).maxInput+(h n).outLen))
    (A : ℕ → Machine 1) (ha : OAEPGuardedGame.poly (fun n => (A n).cost)) :
    Crypto.Negligible (fun n => Real.toNNReal (partialAdv (h n) (List.drop (8+(f n).h))
      (T n).t (T n).impl (A n))) := by
  exact from_partialHard f T hard h hh A ha

end Foundations.OAEPOracleHardness
