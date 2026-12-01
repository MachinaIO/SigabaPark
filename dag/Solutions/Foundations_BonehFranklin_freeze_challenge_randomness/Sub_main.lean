import Definitions.Def_Foundations_BonehFranklinFreeze

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.Freeze
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)

theorem solution {R : Type} (P : CP) (p : IBE.Params) (d : Ticket) (key : Fin P.val.q → Word)
    (idx : ℕ) (b : Bool) (enc : R → Word → PMF Word) (μ : PMF R) (A : Machine 3) (input : Word) :
    A.runWith (dispatch P p d key (fun m => μ.bind fun v => enc v m) idx b) input {} =
      μ.bind fun v => A.runWith (dispatch P p d key (enc v) idx b) input {} :=
  Foundations.BonehFranklin.Freeze.adaptive P p d key idx b enc μ A input
