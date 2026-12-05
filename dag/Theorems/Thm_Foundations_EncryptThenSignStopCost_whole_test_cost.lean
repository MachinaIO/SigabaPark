import Definitions.Def_Foundations_EncryptThenSignStopCost

open Foundations Foundations.EncryptThenSignStopCost SigabaNeo TDFExchange EncryptThenSignIntegrity EncryptThenSignStopTape

theorem Foundations.EncryptThenSignStopCost.whole_test_cost (B T : ℕ) (b : Signature.Params) (s : Impl Signature.sig) (pk rid : W) :
    (machine B T b s pk rid).cost ≤ budget B T (s.machine Signature.Alg.verify).cost := by
  sorry
