import Definitions.Def_Foundations_SigmaOrRawLive

namespace Foundations.SigmaOrRawLive
open SigabaNeo Cslib IDHostCircuit SigmaActiveFiveGame
open SigmaOrRawIndex (Args domain)
open SigmaOrRawPrepared (Word slot next rq ok ix)

theorem _root_.solution (i : Args) (M : Machine) (b : Bool) (s : Bank) (q : Word)
    (fit : (encodeTuple [b::pack s,q]).length ≤ i.N) (cap : s.length ≤ i.T)
    (bad : ¬ ∃ j c,decodeArgs 2 q=some [unary j,c]) :
    (SigmaOrRawAnswer.stage i M).M.run (encodeTuple [b::pack s,q])=PMF.pure (encodeTuple [[],b::pack s]) := by
  apply invalid <;> assumption

end Foundations.SigmaOrRawLive
