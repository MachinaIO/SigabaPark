import Definitions.Def_Foundations_BonehBoyenNonceException

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.NonceException
open SigabaNeo Cslib PuncturedPoints CertifiedOutput
open scoped ENNReal

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] (p : Signature.Params)
    (Q : ℕ) (a : F) (read : Word → F) (encode : F × F → Word) (pk : F → Word) (A : Machine 1)
    (msg nonce : Word → F) :
    let program := FreshForgery.before p Q a read encode pk A
    (FreshForgery.reveal (Q+2) program (fun z => msg z.1)).toOuterMeasure
        {t | msg t.1.1.1∉t.1.2 ∧ t.2=nonce t.1.1.1} ≤ (Fintype.card F : ℝ≥0∞)⁻¹ :=
  Foundations.BonehBoyen.NonceException.adaptive p Q a read encode pk A msg nonce
