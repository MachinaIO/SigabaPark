import Definitions.Def_Foundations_BonehBoyenForgeryOutput

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.ForgeryOutput
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashWires RSAHashStages ShamirRoot PuncturedPoints
variable {K G H T : Type} [Field K] [AddCommGroup G] [Module K G]
variable [AddCommGroup H] [Module K H] [AddCommGroup T] [Module K T]

theorem solution (P : CP) (v w d : F P) :
    (circuit P).M.cost ≤ (circuit P).bound ∧
    (circuit P).M.run (encodeTuple [PuncturedTape.word P v,P.val.g1 w.val,P.val.g1 d.val]) =
      PMF.pure (P.val.g1 (v*(w-d)).val) := by
  apply Foundations.BonehBoyen.ForgeryOutput.clock <;> assumption
