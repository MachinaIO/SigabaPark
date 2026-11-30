import Definitions.Def_Foundations_SaltedVerificationTape

open Foundations Foundations.SaltedVerificationTape Cslib SigabaNeo TDFExchange LinearSigma.Generic

theorem solution (p : Signature.Params) (s : Impl Signature.sig) (mode : Bool) (b : ℕ) (H : Machine) :
    (machine p s mode b H).cost ≤ charge b H.cost * (500000*(routeK*(b+1)^4)*
      RevocationTree.Call.singleCost (s.machine Signature.Alg.verify).cost) := by
  exact Foundations.SaltedVerificationTape.cost p s mode b H
