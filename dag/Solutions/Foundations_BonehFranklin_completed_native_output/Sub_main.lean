import Definitions.Def_Foundations_BonehFranklinNativePorts

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.NativePorts
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open CompletedPorts (S)

theorem solution (P : CP) (p : IBE.Params) (C : Components) (idx : ℕ) (b : Bool) (A : Machine 3) :
    (privacyExp P.val p C b A).map Prod.fst =
      (setup P.val).bind fun k => (BLSGroupROM.uniformScalar P).bind fun β =>
        (trial P p C idx b β k.1 k.2 A).map Prod.fst :=
  Foundations.BonehFranklin.NativePorts.native P p C idx b A
