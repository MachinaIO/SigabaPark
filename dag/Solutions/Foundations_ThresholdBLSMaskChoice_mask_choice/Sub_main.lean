import Definitions.Def_Foundations_ThresholdBLSMaskChoice

open Foundations
open Foundations.ThresholdBLSMaskChoice
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib NumberKit

theorem solution (xs : List Entry) (bs : W) (h : bs.length=xs.length) :
    (machine xs).run bs=PMF.pure (select xs bs) := by
  apply Foundations.ThresholdBLSMaskChoice.law <;> assumption
