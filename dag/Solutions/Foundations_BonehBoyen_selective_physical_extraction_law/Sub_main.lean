import Definitions.Def_Foundations_BonehBoyenSelectiveKeyPort

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.SelectiveKeyPort
open SigabaNeo Cslib SelectiveHybrid PuncturedPoints
open scoped ENNReal

theorem solution (P : CP) (hq : 3<P.val.q) (p : IBE.Params) (C : Selective.Components) (decode : Word → Option (F P))
    (b : Bool) (a β ρ : F P) (t : ℕ) (A : Machine 3) :
    BLSOnlineLoss.Dominates ((BLSBoundedReduction.keep t)^A.time)
      (A.runWith (handler (pairingEncoding P.val C decode) p false b a β ρ) (IBE.paramsWord p) none)
      ((A.runWith (ports P p C decode b a β ρ t) (IBE.paramsWord p) none).map (Prod.map id (project a β))) :=
  Foundations.BonehBoyen.SelectiveKeyPort.adaptive P hq p C decode b a β ρ t A
