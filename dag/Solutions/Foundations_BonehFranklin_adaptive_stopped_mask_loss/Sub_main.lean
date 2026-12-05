import Definitions.Def_Foundations_BonehFranklinBoundedPorts

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.BoundedPorts
open SigabaNeo Cslib IndexedSimulator
open scoped ENNReal

theorem solution (P : CP) (p : IBE.Params) (C : Components) (d : Ticket)
    (A : Machine 3) (idx t : ℕ) (b : Bool) :
    BLSOnlineLoss.Dominates ((BLSBoundedReduction.keep t)^A.time) (experiment P p C d idx b A)
      (A.runWith (ports P p d (extraction P d) (body d C) (draw P idx t) b)
        (encodeTuple [IBE.paramsWord p,d.masterTwist]) {}) :=
  Foundations.BonehFranklin.BoundedPorts.adaptive P p C d A idx t b
