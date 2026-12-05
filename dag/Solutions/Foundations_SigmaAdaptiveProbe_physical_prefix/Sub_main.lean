import Definitions.Def_Foundations_SigmaAdaptiveProbe

namespace Foundations.SigmaAdaptiveProbe
open SigabaNeo Cslib IDNamedFork IDCompiledCost IDHostCircuit MerkleBounds ShamirRoot
open IDBankRouting (enc)
open IDChallengeBankTape (answers history)

theorem _root_.solution (i : Arg) (x bits : List Bool) (v : Fin i.r → C i.h)
    (cap : (IDPairLoader.outer bits x).length ≤ i.N) :
    let z := evaluate i.A x bits v
    (machine i).run (enc (IDPairLoader.outer bits x,List.ofFn v,[]))=PMF.pure (unary (min i.r z.2.length)) := by
  apply run <;> assumption

end Foundations.SigmaAdaptiveProbe
