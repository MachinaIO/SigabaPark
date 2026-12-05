import Definitions.Def_Foundations_SaltedForgeryTape

open Foundations Foundations.SaltedForgeryTape SigabaNeo TDFExchange LinearSigma.Generic

theorem solution (mode : Bool) (b k : ℕ) (H : Machine) : (request mode b k H).cost ≤
    500000*(charge b (GGMHM.KM*(3*k+2)^2)*(500000*(routeK*(b+1)^4)*(Carry.onFirstFactor (cap b)*H.cost)))*
      (routeK*(b+1)^4) := by
  exact Foundations.SaltedForgeryTape.requestCost mode b k H
