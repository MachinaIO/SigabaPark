import Definitions.Def_Foundations_BonehBoyenPuncturedKeyGen

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.PuncturedKeyGen
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashWires RSAHashStages ShamirRoot CurveField PuncturedPoints

theorem solution (P : CP) (hq : 3<P.val.q) (a b i j κ δ t : F P) :
    let ks := PuncturedPoints.key P (pt P a) (pt P b) i j κ δ t
    (stage P).M.cost≤(stage P).bound ∧
    (stage P).M.run (encodeTuple (raw P i j κ δ t++[P.val.g1 a.val,P.val.g1 b.val])) =
      PMF.pure (encodeTuple [encodeTuple [P.val.curve.encPoint ks.1,P.val.curve.encPoint ks.2]]) := by
  apply Foundations.BonehBoyen.PuncturedKeyGen.run <;> assumption
