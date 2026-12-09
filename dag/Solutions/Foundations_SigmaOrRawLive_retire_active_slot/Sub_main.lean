import Definitions.Def_Foundations_SigmaOrRawLive

namespace Foundations.SigmaOrRawLive
open SigabaNeo Cslib IDHostCircuit SigmaActiveFiveGame
open SigmaOrRawIndex (Args domain)
open SigmaOrRawPrepared (Word slot next rq ok ix)

theorem _root_.solution (i : Args) (M : Machine) (s : Bank) (j : ℕ) (c st : Word)
    (fit : (encodeTuple [false::pack s,encodeTuple [unary j,c]]).length ≤ i.N)
    (space : s.length < i.T) (live : s[j]?=some (some st)) :
    (SigmaOrRawAnswer.stage i M).M.run (encodeTuple [false::pack s,encodeTuple [unary j,c]])=
      (M.run (i.rq++encodeTuple [st,c])).map (fun z => encodeTuple [nth 0 z,false::pack (s.set j none)]) := by
  apply Foundations.SigmaOrRawLive.live <;> assumption

end Foundations.SigmaOrRawLive
