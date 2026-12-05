import Definitions.Def_Foundations_BonehBoyenKDFGate

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.KDFGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Pairing PuncturedPoints BLSPairingCalls
open ShamirRoot RSAHashWires RSAHashStages

theorem solution : ∃ K d : ℕ, ∀ (P : CP) (E : Evaluator P.val),
    (gate P E).M.cost ≤ K*(BLSVerifyMachine.inputLen P+BLSVerifyMachine.targetLen P+pairCost E+1)^d := by
  apply Foundations.BonehBoyen.KDFGate.cost <;> assumption
