import Definitions.Def_Foundations_BonehFranklinAdaptive

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.Adaptive
open SigabaNeo Cslib ROM Pairing

theorem Foundations.BonehFranklin.adaptive_marked_privacy (P : CP) (β : Fin P.val.q) (μ : PMF Bool) (p : IBE.Params)
    (C : Components) (b : Bool) (A : Machine 3) :
    (experiment P β μ p C b A).map (Prod.map id (view P β)) = privacyExp P.val p C b A := by sorry
