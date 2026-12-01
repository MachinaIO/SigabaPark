import Definitions.Def_Foundations_IdealCipherSearch

/-- Theorem 4.12 in denominator-cleared form for the uniform ideal-cipher experiment.
The failure mass is at most k / n.descFactorial q, hence at most k / (n-q)^q when q<n. -/
theorem Foundations.IdealCipherSearch.exhaustive (k n q : ℕ) [NeZero k] (xs : Fin q ↪ Fin n) :
    Cslib.OracleComp.IsCostBounded standardCost (program (k := k) xs) q ∧
    Cslib.OracleComp.IsCostBounded idealCost (program (k := k) xs) (k*q) ∧
    queryCounts k q = (q, k*q) ∧
    Fintype.card {s : Sample k n // guess xs s ≠ some s.1} * n.descFactorial q ≤
      k * Fintype.card (Sample k n) ∧
    (q < n → failure (k := k) xs ≤ (k : ℝ) / (n - q : ℕ)^q) := by
  sorry
