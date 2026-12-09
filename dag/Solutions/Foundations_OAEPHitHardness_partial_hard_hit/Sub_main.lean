import Definitions.Def_Foundations_OAEPHitHardness

namespace Foundations.OAEPHitHardness
open SigabaNeo Cslib ROM OAEPGuardedGame MerkleBounds
open scoped NNReal


theorem _root_.solution (f : ℕ → Format) (D : ℕ → Trapdoor) (A : ℕ → Machine 1)
    (widths : poly (fun n => (f n).h+(f n).z)) (clock : poly (fun n => (A n).cost))
    (hard : partialHard f D) :
    let p := fun n => OAEPMaskingROM.params (f n).h (f n).z
    let target := fun n (t : TDF.Instance) => true::t.x.drop (8+(f n).h)
    Crypto.Negligible (fun n => Real.toNNReal (prob
      (OAEPTargetHit.joint (p n) (OAEPTargetHit.inputs (D n) (target n)) (A n)) (fun z => z.1∈z.2))) := by
  exact guarded f D A widths clock hard

end Foundations.OAEPHitHardness
