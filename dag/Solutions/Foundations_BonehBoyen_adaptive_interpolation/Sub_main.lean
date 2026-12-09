import Definitions.Def_Foundations_BonehBoyenAdaptivePolynomial

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.AdaptivePolynomial
open SigabaNeo Cslib Cslib.Probability
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem solution {α : Type} (k : ℕ) (P : ProbOracleComp (Reply F) α) :
    (Probability.PMF.uniformOfFintype (Fin k → F)).bind (fun cs =>
      ProbOracleComp.runWith (lookup k (fun x => evalPoly x (List.ofFn cs))) P []) =
    (Probability.PMF.uniformOfFintype (F → F)).bind (fun f => ProbOracleComp.runWith (lookup k f) P []) := by
  apply Foundations.BonehBoyen.AdaptivePolynomial.adaptive <;> assumption
