import Definitions.Def_Foundations_ThresholdBLSGroupedSolve

open Foundations Foundations.ThresholdBLSGroupedSolve
open SigabaNeo ThresholdBLSSelection ThresholdSpanTape
variable {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ) (M : Row counts → Linear q d)

theorem solution (J : Finset (Fin n))
    (denied : ¬ThresholdSpanSharing.accepts M (ThresholdBLSSpan.rows Sigma.fst J)) :
    ∃ u,((machine counts M).run (List.ofFn fun i => decide (i∈J))).map
      (ThresholdSpanCompleteSolver.decode q d) = PMF.pure (some u) ∧
      ∀ i : Row counts,i.1∈J → M i (1,u)=0 := by
  exact Foundations.ThresholdBLSGroupedSolve.run counts M J denied
