import Definitions.Def_Foundations_BonehBoyenPolynomialOracle

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.PolynomialOracle
open SigabaNeo Cslib
variable {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]

theorem solution (p : Signature.Params) (Q : ℕ) (a : F) (B : G) (cs : List F)
    (ex : F → Bool) (he : ∀ x, ex x=decide (a=x)) (read : Word → F)
    (encode : F × G → Word) (pk : Word) (A : Machine 1) :
    A.runWith (AdaptiveForgery.oracle p Q (fun w => PMF.pure
      (encode (response B cs (powers a B 0 cs.length) ex (read w)))))
      (encodeTuple [Signature.paramsWord p,pk]) [] =
    A.runWith (AdaptiveForgery.oracle p Q (fun w => PMF.pure (encode
      (Prod.map id (fun z : F => z • B) (sgSign a (evalPoly a cs) (read w) (evalPoly (read w) cs))))))
      (encodeTuple [Signature.paramsWord p,pk]) [] := by
  apply Foundations.BonehBoyen.PolynomialOracle.transcript <;> assumption
