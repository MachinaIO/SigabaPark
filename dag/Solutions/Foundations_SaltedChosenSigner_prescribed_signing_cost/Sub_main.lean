import Definitions.Def_Foundations_SaltedChosenSigner

open Foundations Foundations.SaltedChosenSigner SigabaNeo TDFExchange

theorem solution (p : Signature.Params) (s : Impl Signature.sig) (mode : Bool) (b : ℕ) (H : Machine) :
    let a := routeK*(b+1)^4
    let c := Carry.onFirstFactor (cap b)
    (machine p s mode b H).cost ≤ 500000*a*(500000*(c*(c*H.cost))*
      (500000*a*(c*RevocationTree.Call.singleCost (s.machine Signature.Alg.sign).cost))) := by
  exact Foundations.SaltedChosenSigner.cost p s mode b H
