import Definitions.Def_Foundations_DecayBudget

open Foundations SigabaNeo Cslib.Probability.PMF DecayBudget

theorem Foundations.DecayBudget.bit_arithmetic (bits s u : ℕ) (e f Q R : ℝ) (he : |e| ≤ 1/2^(bits+1 : ℕ))
    (hf : |f| ≤ 1/2^(bits+1 : ℕ)) (hQ : |Q| ≤ 2^s) (hR : |R| ≤ 2^u)
    (hs : |e| ≤ 1/2^(bits+s : ℕ)) :
    |e+f| ≤ 1/2^bits ∧ |Q+R| ≤ 2^(max s u + 1) ∧ |Q*R| ≤ 2^(s+u) ∧
    |Q*e| ≤ 1/2^bits := by
  sorry
