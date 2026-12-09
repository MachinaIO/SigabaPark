import Definitions.Def_Foundations_BonehBoyenPublicSchedule

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.PublicSchedule
open SigabaNeo Cslib
variable {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]

theorem Foundations.BonehBoyen.public_root_schedule (p : Signature.Params) (a δ blind : F) (B : G) (us : List F) (good : -a∉us)
    (read : Word → F) (enc : F × G → Word) (ex : Bool) (hδ : δ≠0) (pk : Word) (A : Machine 1) :
    A.runWith (RootSchedule.oracle p (slots us blind (PolynomialOracle.powers a B 0 us.length)) ex δ read enc)
      (encodeTuple [Signature.paramsWord p,pk]) [] =
    A.runWith (RootSchedule.reference p us ex a δ (blind*ExceptionalSchedule.value us a) B read enc)
      (encodeTuple [Signature.paramsWord p,pk]) [] := by sorry
