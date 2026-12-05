import Definitions.Def_Foundations_BonehBoyenPuncturedTape

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.PuncturedTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashWires RSAHashStages ShamirRoot PuncturedPoints

theorem solution (P : CP) (a b target j κ δ t : F P) :
    let dist := j-target
    let ks := PuncturedPoints.key P (pt P a) (pt P b) target j κ δ t
    (stage P).M.cost≤(stage P).bound ∧
    (stage P).M.run (encodeTuple (input P (δ+κ*t) (dist*t) (-κ/dist) (-1/dist) t
      (P.val.g1 a.val) (P.val.g1 b.val))) =
      PMF.pure (encodeTuple [encodeTuple [P.val.curve.encPoint ks.1,P.val.curve.encPoint ks.2]]) := by
  apply Foundations.BonehBoyen.PuncturedTape.extraction <;> assumption
