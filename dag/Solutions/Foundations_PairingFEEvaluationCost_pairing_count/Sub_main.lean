import Definitions.Def_Foundations_PairingFEEvaluationCost

open Foundations Foundations.PairingFEEvaluationCost
open Pairing PairingFunctionalEvaluation QuadraticPairingFE
variable (P : Certified.Params) {I : Type}

theorem solution (ct : QuadraticPairingFE.Cipher I) (rows : List (I × I)) (f : I × I → F P) (key : TwistPoint) :
    evaluate P ct rows f key = (QuadraticPairingFE.decrypt P ct rows f key,1+2*rows.length) := by
  apply PairingFEEvaluationCost.exact_calls <;> assumption
