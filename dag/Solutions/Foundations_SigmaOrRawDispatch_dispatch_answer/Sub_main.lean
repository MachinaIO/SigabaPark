import Definitions.Def_Foundations_SigmaOrRawDispatch

namespace Foundations.SigmaOrRawDispatch
open SigabaNeo Cslib ShamirRoot SigmaActiveFiveGame
open SigmaOrRawIndex (Args)
open SigmaOrRawPrepared (Word slot next rq ok ctx)

theorem _root_.solution (i : Args) (M : Machine) (b : Bool) (s : Bank) (q : Word)
    (fit : (encodeTuple [b::pack s,q]).length ≤ i.N) (cap : s.length ≤ i.T)
    (D : PMF Word) (respond : M.run (rq i s q)=D.map (fun z => encodeTuple [z])) :
    (SigmaOrRawAnswer.stage i M).M.run (encodeTuple [b::pack s,q])=
      D.map (fun z => SigmaOrRawAnswerGate.out i.T b s (ok q) (slot i s q) z (next i s q)) := by
  apply run <;> assumption

end Foundations.SigmaOrRawDispatch
