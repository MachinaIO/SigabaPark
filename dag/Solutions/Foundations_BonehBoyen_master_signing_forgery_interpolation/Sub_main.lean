import Definitions.Def_Foundations_BonehBoyenStrongTranscript

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.StrongTranscript
open SigabaNeo Cslib
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem solution (p : Signature.Params) (Q : ℕ) (a : F)
    (read : Word → F) (encode : F × F → Word) (pk : F → Word) (A : Machine 1) :
    let P := game p Q a read encode pk A
    (Probability.PMF.uniformOfFintype (Fin (Q+2) → F)).bind (fun cs =>
      ProbOracleComp.runWith (AdaptivePolynomial.lookup (Q+2) (fun x => evalPoly x (List.ofFn cs))) P []) =
    (Probability.PMF.uniformOfFintype (F → F)).bind (fun f =>
      ProbOracleComp.runWith (AdaptivePolynomial.lookup (Q+2) f) P []) := by
  apply Foundations.BonehBoyen.StrongTranscript.interpolation <;> assumption
