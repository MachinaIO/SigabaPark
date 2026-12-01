import Definitions.Def_Foundations_BonehBoyenOnlineSchedule

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.OnlineSchedule
open Cslib SigabaNeo
open AdaptiveForgery
variable {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]

theorem solution [Fintype F] (us : List F) (a : F) (ok : -a∉us) :
    (Probability.PMF.uniformOfFintype F).map (fun b => b*ExceptionalSchedule.value us a) =
      Probability.PMF.uniformOfFintype F := by
  apply Foundations.BonehBoyen.OnlineSchedule.blind <;> assumption
