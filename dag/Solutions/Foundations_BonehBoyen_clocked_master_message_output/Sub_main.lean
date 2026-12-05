import Definitions.Def_Foundations_BonehBoyenMasterMachine

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.MasterMachine
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib PuncturedPoints
open RSAHashStages RSAHashWires ShamirRoot

theorem solution (P : CP) (d : ℕ) (E : Evaluator P.val) (m h : F P) :
    (stage P d E).M.run (encodeTuple [CurveField.word P.val.q m.val,P.val.g2 h.val]) =
      PMF.pure (P.val.gt (h*m^(d+1)).val) :=
  Foundations.BonehBoyen.MasterMachine.run P d E m h
