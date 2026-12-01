import Definitions.Def_Foundations_SigmaOrRawOpening

namespace Foundations.SigmaOrRawOpening
open SigabaNeo Cslib IDHostCircuit ShamirRoot SigmaActiveFiveGame SigmaOrRawFields

theorem _root_.solution (i : SigmaOrRawIndex.Args) (M : SigabaNeo.Machine) (b : Bool) (s : Bank) (q : W)
    (cap : (encodeTuple [b::pack s,q]).length ≤ i.N) (bounded : s.length ≤ i.T)
    (D : PMF (W × W)) (commit : M.run i.rq=D.map (fun z => encodeTuple [z.1,z.2])) :
    (machine i M).run (encodeTuple [b::pack s,q])=
      D.map (fun z => SigmaOrRawOpen.reply i.T b s z.1 z.2) := by
  apply run <;> assumption

end Foundations.SigmaOrRawOpening
