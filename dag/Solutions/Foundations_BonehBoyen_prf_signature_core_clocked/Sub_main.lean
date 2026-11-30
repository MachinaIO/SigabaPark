import Definitions.Def_Foundations_BonehBoyenPRFSigner

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.PRFSigner
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashStages RSAHashWires ShamirRoot CurveField

theorem solution (g : Group) (hv : g.curve.Valid) (hq : 1<g.q) (a b m r : Fin g.q) :
    (core g).M.run (encodeTuple (fields g.q [a.val,b.val,m.val,r.val])) =
      PMF.pure (encodeTuple [answer g a b m r]) := by
  apply Foundations.BonehBoyen.PRFSigner.run <;> assumption
