import Theorems.Thm_OpenProblems_HighSparkGapSVP_V2_enumerable_polybit_high_spark_reduction
import Theorems.Thm_OpenProblems_HighSparkGapSVP_V2_dense_variable_polybit_high_spark_reduction

open OpenProblems.HighSparkGapSVP_V2

theorem solution :
    ∀ (numVars numClauses : ℕ), 4 ≤ numVars → numVars ≤ numClauses →
      ∃ (q N m τY τN k S : ℕ)
        (red : ThreeCNF numVars numClauses → Matrix (Fin N) (Fin m) (ZMod q)),
        isPolyBitHighSparkSpec numVars numClauses q N m τY τN k S red  := by
  intro n c hn hc
  by_cases h : 2^n ≤ (n+c+1)^2
  · exact enumerable_polybit_high_spark_reduction n c hn hc h
  · exact dense_variable_polybit_high_spark_reduction n c hn hc (by omega)
