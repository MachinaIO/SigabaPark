import Definitions.Def_Foundations_BonehBoyenRootSchedule

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.RootSchedule
open SigabaNeo Cslib
variable {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]

theorem solution (p : Signature.Params) (tags : List F) (swap : Bool) (a δ h : F)
    (hd : δ≠0) (B : G) (read : Word → F) (enc : F × G → Word)
    (pk : Word) (A : Machine 1) :
    A.runWith (oracle p (slots a h B tags) swap δ read enc) (encodeTuple [Signature.paramsWord p,pk]) [] =
      A.runWith (reference p tags swap a δ h B read enc) (encodeTuple [Signature.paramsWord p,pk]) [] := by
  apply Foundations.BonehBoyen.RootSchedule.transcript <;> assumption
