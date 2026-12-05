import Definitions.Def_Foundations_EncryptThenSignStopCost

open Foundations Foundations.EncryptThenSignStopCost SigabaNeo TDFExchange EncryptThenSignIntegrity EncryptThenSignStopTape

theorem solution (B T : ℕ) (b : Signature.Params) (s : Impl Signature.sig) (pk rid : W) :
    (machine B T b s pk rid).cost ≤ budget B T (s.machine Signature.Alg.verify).cost := by
  exact Foundations.EncryptThenSignStopCost.cost B T b s pk rid
