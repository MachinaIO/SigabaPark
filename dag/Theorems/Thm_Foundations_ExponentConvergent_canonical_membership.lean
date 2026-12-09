import Definitions.Def_Foundations_RSA
import Mathlib.NumberTheory.DiophantineApproximation.Basic

theorem Foundations.ExponentConvergent.canonical_membership (p q e d k : ℕ)
    (hp : 2 ≤ p) (order : p ≤ q) (balance : q ≤ 2*p)
    (hd : 1 ≤ d) (small : (3*d)^4 < p*q)
    (canonical : e < (p-1)*(q-1)) (inverse : e*d = k*((p-1)*(q-1))+1) :
    ∃ i : ℕ, ((e:ℝ)/(p*q)).convergent i = (k:ℚ)/d ∧
      (((e:ℝ)/(p*q)).convergent i).den = d := by
  sorry
