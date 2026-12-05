import Definitions.Def_Foundations_BonehFranklinAdaptive

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.Adaptive
open SigabaNeo Cslib ROM Pairing

theorem solution (P : CP) (β : Fin P.val.q) (μ : PMF Bool) (p : IBE.Params)
    (C : Components) (b : Bool) (A : Machine 3) :
    (experiment P β μ p C b A).map (Prod.map id (view P β)) = privacyExp P.val p C b A := by
  apply Foundations.BonehFranklin.Adaptive.adaptive <;> assumption
