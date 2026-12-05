import Definitions.Def_Foundations_RSARevealBounded

open Foundations Foundations.RSARevealBounded RevealInversion RSARevealRange RSARevealResidues RSARevealExperiment RSARevealKeyGame
variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [Nonempty R]

theorem solution (l e Q t T : ℕ) (hl : 0<l) (hepos : 0<e) (hkeys : (RSA.primePairs l e).Nonempty)
    (A : Driver I R) (budget : ∀ (k : Pair l e) (r : R) (xs : Roots I e (targets hl k)) i v log,
      run (A (modulus k) r) (fun j => (xs.val j)^e) (fun j => some (xs.val j)) t []=some ((i,v),log) →
        (log.map Prod.fst).toFinset.card≤Q) :
    (∑ k : Pair l e, ∑ r : R, realRate l e hl t A k r) / ((RSA.primePairs l e).card*Fintype.card R:ℝ) ≤
      2.72*(Q+1)*((∑ k : Pair l e, ∑ r : R, rate l e hl t Q T A k r) /
        ((RSA.primePairs l e).card*Fintype.card R:ℝ) + Fintype.card I*(3/4:ℝ)^T) := by
  exact Foundations.RSARevealBounded.keys l e Q t T hl hepos hkeys A budget
