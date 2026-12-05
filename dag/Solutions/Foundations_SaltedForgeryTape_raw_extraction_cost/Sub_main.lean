import Definitions.Def_Foundations_SaltedForgeryTape

open Foundations Foundations.SaltedForgeryTape SigabaNeo TDFExchange LinearSigma.Generic

theorem solution (mode : Bool) (b : ℕ) (H : Machine) :
    (extract mode b H).cost ≤ charge b H.cost * (routeK*(b+1)^4) := by
  exact Foundations.SaltedForgeryTape.extractCost mode b H
