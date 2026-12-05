import Definitions.Def_Foundations_RSARevealFixedMask

open Foundations Foundations.RSARevealFixedMask Foundations.RevealInversion Foundations.RSARevealRange Foundations.RSARevealResidues Foundations.RSARevealExperiment Foundations.RSARevealKeyGame

theorem solution {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [Nonempty R]
    (l e Q t T : ℕ) (hl : 0<l) (hepos : 0<e) (hkeys : (RSA.primePairs l e).Nonempty)
    (A : Driver I R) (budget : ∀ (k : Pair l e) (r : R) (xs : Roots I e (targets hl k)) i v log,
      run (A (modulus k) r) (fun j => (xs.val j)^e) (fun j => some (xs.val j)) t []=some ((i,v),log) →
        (log.map Prod.fst).toFinset.card≤Q) :
    ∃ m : I → Bool, avg (fun k : Pair l e => avg (realRate l e hl t A k)) ≤
      2.72*(Q+1)*(rate l e hl t T A m + Fintype.card I*(3/4:ℝ)^T) := by
  exact Foundations.RSARevealFixedMask.security l e Q t T hl hepos hkeys A budget
