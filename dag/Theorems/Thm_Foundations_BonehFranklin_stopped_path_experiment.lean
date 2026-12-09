import Definitions.Def_Foundations_BonehFranklinStoppedPaths

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.StoppedPaths
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)

theorem Foundations.BonehFranklin.stopped_path_experiment (P : CP) (p : IBE.Params) (C : Components) (d : Ticket)
    (idx : ℕ) (b : Bool) (fallback : Handler P) (A : Machine 3)
    (z : Word × IndexedSimulator.State P) (live : z.2.stopped=false) :
    A.runWith (continueWith P (oracle P p C d idx b) fallback)
      (encodeTuple [IBE.paramsWord p,d.masterTwist]) {} z =
    IndexedSimulator.experiment P p C d idx b A z := by sorry
