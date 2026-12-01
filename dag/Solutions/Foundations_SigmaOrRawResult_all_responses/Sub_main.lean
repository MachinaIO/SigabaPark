import Definitions.Def_Foundations_SigmaOrRawResult

namespace Foundations.SigmaOrRawResult
open SigabaNeo Cslib ShamirRoot IDHostCircuit SigmaActiveFiveGame
open SigmaOrRawIndex (Args)
open SigmaOrRawPrepared (Word slot next rq ok ctx)

theorem _root_.solution (i : Args) (M : Machine) (b : Bool) (s : Bank) (q : Word)
    (fit : (encodeTuple [b::pack s,q]).length ≤ i.N) (cap : s.length ≤ i.T) :
    (SigmaOrRawAnswer.stage i M).M.run (encodeTuple [b::pack s,q])=
      (M.run (rq i s q)).map (fun res => SigmaOrRawAnswerGate.out i.T b s (ok q) (slot i s q) (nth 0 res) (next i s q)) := by
  apply run <;> assumption

end Foundations.SigmaOrRawResult
