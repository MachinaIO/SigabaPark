import Definitions.Def_Foundations_BonehBoyenSignMachine

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.SignMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open ShamirRoot RSAHashWires RSAHashStages CurveField

theorem Foundations.BonehBoyen.signature_core_clocked (g : Group) (hv : g.curve.Valid) (hq : 1<g.q) (a b m d : Fin g.q)
    (H : Pairing.BasePoint) (hH : CurvePoint.reduced g.curve H) :
    (core g).M.run (encodeTuple (input g a b m d H)) =
      PMF.pure (encodeTuple [signature g (nonce g a b m d) (g.curve.smul (inverse g d) H)]) := by sorry
