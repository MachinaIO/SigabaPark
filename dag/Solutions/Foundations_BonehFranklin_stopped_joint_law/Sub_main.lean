import Definitions.Def_Foundations_BonehFranklinStoppedEvent

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.StoppedEvent
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open CompletedPorts (S)

theorem solution (P : CP) (p : IBE.Params) (C : Components) (idx : ℕ) (b : Bool) (A : Machine 3) :
    (privacyExp P.val p C b A).map nativeView =
      (setup P.val).bind fun k => (BLSGroupROM.uniformScalar P).bind fun β =>
        (NativePorts.trial P p C idx b β k.1 k.2 A).map view :=
  Foundations.BonehFranklin.StoppedEvent.agreement P p C idx b A
