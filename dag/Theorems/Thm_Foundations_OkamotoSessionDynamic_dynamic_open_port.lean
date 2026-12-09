import Definitions.Def_Foundations_OkamotoSessionDynamic

namespace Foundations.OkamotoSessionDynamic
open SigabaNeo Cslib IDHostCircuit ShamirRoot SigmaActiveFiveGame
open SigmaOrRawFields (fields flatten)

theorem dynamic_open_port (i : SigmaOrRawIndex.Args) (M : SigabaNeo.Machine) (b : Bool) (s : Bank) (q : W)
    (cap : (encodeTuple [b::pack s,q]).length ≤ i.N) (bounded : s.length ≤ i.T)
    (D : PMF (W × W)) (commit : M.run q=D.map (fun z => encodeTuple [z.1,z.2])) :
    (machine i M).run (encodeTuple [b::pack s,q])=
      D.map (fun z => SigmaOrRawOpen.reply i.T b s z.1 z.2) := by
  apply Foundations.OkamotoSessionDynamic.run <;> assumption

end Foundations.OkamotoSessionDynamic
