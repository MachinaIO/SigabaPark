import Definitions.Def_Foundations_BonehBoyenSelectiveHybrid

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.SelectiveHybrid
open SigabaNeo Cslib
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem solution (E : Encoding F) (p : IBE.Params) (bit : Bool) (a b ρ : F)
    (A : Machine 3) :
    (A.runWith (handler E p true bit a b ρ) (IBE.paramsWord p) none).map
      (Prod.map id (project a b)) = A.runWith (handler E p false bit a b ρ) (IBE.paramsWord p) none := by
  apply Foundations.BonehBoyen.SelectiveHybrid.adaptive <;> assumption
