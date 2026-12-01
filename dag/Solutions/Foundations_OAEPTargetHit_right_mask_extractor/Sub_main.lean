import Definitions.Def_Foundations_OAEPTargetHit

namespace Foundations.OAEPTargetHit
open SigabaNeo Cslib ROM OAEPGuardedGame OAEPCacheAddress
open scoped ENNReal


theorem _root_.solution : ∃ C d : ℕ,∀ (f : Format) (D : Trapdoor) (A : Machine 1),
    let p := OAEPMaskingROM.params f.h f.z
    let right := List.drop (8+f.h) (α := Bool)
    ∃ B : Machine,B.cost≤C*(1+f.h+f.z+A.cost)^d ∧
      prob (joint p (inputs D (fun t => true::right t.x)) A) (fun z => z.1∈z.2) ≤
        A.time*TDF.powAdv right D.t D.impl B := by
  exact uniform

end Foundations.OAEPTargetHit
