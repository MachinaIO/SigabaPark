import Definitions.Def_Foundations_BonehBoyenOnlineSchedule

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.OnlineSchedule
open Cslib SigabaNeo
open AdaptiveForgery
variable {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]

theorem solution (p : Signature.Params) (den : PMF F) (Q : ℕ) (a δ h : F) (B : G)
    (read : Word → F) (enc : F × G → Word) (A : Machine 1) (pk : Word) :
    let μ := den.map (fun d => d-a)
    let input := encodeTuple [Signature.paramsWord p,pk]
    (A.runWith (oracle p Q (fun m => den.map (ordinary a δ h B read enc m))) input []).bind
      (fun z => (reserve μ Q z.2).map (z.1,·)) =
      (draws μ Q).bind fun xs => A.runWith (queue p (programmed a δ h B read enc)) input ([],xs) := by
  apply Foundations.BonehBoyen.OnlineSchedule.translated <;> assumption
