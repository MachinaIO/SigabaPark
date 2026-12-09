import Definitions.Def_Foundations_SigmaAdaptiveProbeMark

namespace Foundations.SigmaAdaptiveProbeMark
open SigabaNeo Cslib IDNamedFork IDCompiledCost SigmaAdaptiveStop
open IDBankRouting (enc)

theorem _root_.solution (i : Arg) (x bits : List Bool) (v : Fin i.r → C i.h) (j : Fin i.r) (k : ℕ)
    (fit : (IDPairLoader.outer bits x).length ≤ i.N) :
    ((SigmaAdaptiveProbe.machine i).run (raw i x bits v k)).map (fun u => decide (j.val<u.length)) =
      PMF.pure (marked i.A x bits v j k) := by
  apply mark <;> assumption

end Foundations.SigmaAdaptiveProbeMark
