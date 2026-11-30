import Definitions.Def_Foundations_BonehBoyenRandomTarget

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.RandomTarget
open SigabaNeo Cslib
variable {F S : Type} [Field F] [Fintype F] [DecidableEq F]

theorem solution (E : SelectiveHybrid.Encoding F) (p : IBE.Params) (bit : Bool)
    (a b ρ : F) (A : Machine 3) :
    let plan := selective E p bit a b ρ
    ((A.runWith (late plan) (IBE.paramsWord p) (none,false)).bind
      (fun r => (reserve r.2).map (r.1,·))) =
      (Probability.PMF.uniformOfFintype F).bind (fun z =>
        A.runWith (start plan) (IBE.paramsWord p) (none,some z)) := by
  apply Foundations.BonehBoyen.RandomTarget.selective_hybrid <;> assumption
