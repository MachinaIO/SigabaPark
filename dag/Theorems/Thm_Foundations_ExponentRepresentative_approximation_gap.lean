import Definitions.Def_Foundations_RSA

open Foundations

theorem Foundations.ExponentRepresentative.approximation_gap (t : ℕ) :
    let e := 26459 + 7216*t
    let k := 11 + 3*t
    (83, 89) ∈ RSA.primePairs 7 e ∧
    (3*3)^4 < 83*89 ∧
    e*3 = k*((83-1)*(89-1)) + 1 ∧
    1/(2*(3:ℚ)^2) < (k:ℚ)/3 - (e:ℚ)/(83*89) := by
  sorry
