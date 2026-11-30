import Definitions.Def_Foundations_OnlineSignatureTape

open Foundations Foundations.OnlineSignatureTape SigabaNeo GGMHM

theorem solution (p : Signature.Params) (one : Impl Signature.sig) (B : ℕ) (hp : (Signature.paramsWord p).length≤B) :
    let M := one.machine Signature.Alg.sign
    (machine p one B).cost ≤ 500000*(KM*(500*(B+1))^2)*
      (500000*(Carry.onFirstFactor (24*(B+1))*RevocationTree.Call.singleCost M.cost)*(KM*(500*(B+1))^2)) := by
  exact Foundations.OnlineSignatureTape.cost p one B hp
