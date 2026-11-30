import Definitions.Def_Foundations_SaltedSignatureTape

open Foundations Foundations.SaltedSignatureTape Cslib SigabaNeo TDFExchange

theorem solution (p : Signature.Params) (s : Impl Signature.sig) (mode : Bool) (b k : ℕ) (H : Machine) :
    (machine p s mode b k H).cost ≤
      500000*(Carry.onFirstFactor (cap b)*(LinearSigma.Generic.charge b (GGMHM.KM*(3*k+2)^2)*
        (500000*(routeK*(b+1)^4)*(Carry.onFirstFactor (cap b)*H.cost))))*
      (500000*(routeK*(b+1)^4)*(Carry.onFirstFactor (cap b)*
        RevocationTree.Call.singleCost (s.machine Signature.Alg.sign).cost)) := by
  exact Foundations.SaltedSignatureTape.cost p s mode b k H
