import Definitions.Def_Foundations_SigmaOrRawIndex

namespace Foundations.SigmaOrRawIndex
open SigmaActiveFiveGame (pack tag)
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP GGMHM ElGamalM MerkleBounds ShamirRoot IDHostCircuit

theorem _root_.solution (i : Args) (b : Bool) (s : SigmaActiveFiveGame.Bank) (q : W)
    (fit : (encodeTuple [b::SigmaActiveFiveGame.pack s,q]).length ≤ i.N) :
    (first i).M.run (encodeTuple [b::SigmaActiveFiveGame.pack s,q])=
      PMF.pure (encodeTuple [i.rq,encodeTuple [unary (min i.T s.length),b::SigmaActiveFiveGame.pack s]]) := by
  apply law <;> assumption

end Foundations.SigmaOrRawIndex
