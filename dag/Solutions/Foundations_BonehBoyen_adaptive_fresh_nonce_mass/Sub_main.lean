import Definitions.Def_Foundations_BonehBoyenFreshForgery

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.FreshForgery
open SigabaNeo Cslib
open scoped ENNReal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem solution (p : Signature.Params) (Q : ℕ) (a : F) (read : Word → F)
    (encode : F × F → Word) (pk : F → Word) (A : Machine 1)
    (msg nonceOf : Word → F) (z : (Word × AdaptiveForgery.Journal) × List F)
    (fresh : msg z.1.1∉z.2) :
    let P := before p Q a read encode pk A
    reveal (Q+2) P (fun r => msg r.1) (z,nonceOf z.1.1) =
      (Fintype.card F : ℝ≥0∞)⁻¹ *
        ((Probability.PMF.uniformOfFintype (F → F)).bind (traced (Q+2) P)) z := by
  apply Foundations.BonehBoyen.FreshForgery.nonce <;> assumption
