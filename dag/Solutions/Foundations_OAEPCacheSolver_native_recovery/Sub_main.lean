import Definitions.Def_Foundations_OAEPCacheSolver

namespace Foundations.OAEPCacheSolver
open SigabaNeo Cslib Cslib.Probability GGM ROM ROMKDF.CacheEncoding OAEPSnapshotSlot
open scoped ENNReal


theorem _root_.solution (g : Bool) (a b : ℕ) (h : Params) (A : Machine 1) (μ : PMF (Word × Word)) :
    let B := OAEPSnapshotMachine.machine h A
    ∃ i≤A.time,∃ j≤A.time,
      (μ.bind fun z => (snapshot h A z.1).map (z.2,·)).toOuterMeasure {p | represented g a b p.1 p.2} ≤
      ((A.time+1:ℕ):ℝ≥0∞)^2 *
        (μ.bind fun z => ((solver g B i j a b).run z.1).map (z.2,·)).toOuterMeasure {p | p.2=p.1} := by
  exact extraction g a b h A μ

end Foundations.OAEPCacheSolver
