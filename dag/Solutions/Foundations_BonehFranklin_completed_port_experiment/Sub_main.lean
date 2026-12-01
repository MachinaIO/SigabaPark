import Definitions.Def_Foundations_BonehFranklinCompletedPorts

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.CompletedPorts
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)

theorem solution (P : CP) (p : IBE.Params) (d : Ticket) (idx : ℕ) (b : Bool)
    (key : Option (S P) → Word) (enc : Option (S P) → Word → PMF Word)
    (A : Machine 3) (input : Word) (z : Word × IndexedSimulator.State P) (live : z.2.stopped=false) :
    A.runWith (reply P p d idx b key enc) input {} z =
      A.runWith (dispatch P p d (fun r => key (some r)) (enc none) idx b) input {} z :=
  Foundations.BonehFranklin.CompletedPorts.adaptive P p d idx b key enc A input z live
