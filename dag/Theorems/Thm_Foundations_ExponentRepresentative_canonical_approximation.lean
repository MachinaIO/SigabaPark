import Definitions.Def_Foundations_RSA

theorem Foundations.ExponentRepresentative.canonical_approximation (p q e d k : ℕ)
    (hp : 2 ≤ p) (order : p ≤ q) (balance : q ≤ 2*p)
    (hd : 1 ≤ d) (small : (3*d)^4 < p*q)
    (canonical : e < (p-1)*(q-1)) (inverse : e*d = k*((p-1)*(q-1))+1) :
    |(e : ℚ)/(p*q) - (k : ℚ)/d| < 1/(2*(d : ℚ)^2) := by
  sorry
