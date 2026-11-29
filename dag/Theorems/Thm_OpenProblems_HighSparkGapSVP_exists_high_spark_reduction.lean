import Definitions.Def_Open_HighSparkGapSVP

open OpenProblems.HighSparkGapSVP

theorem OpenProblems.HighSparkGapSVP.exists_high_spark_reduction :
    ∀ (numVars numClauses : ℕ), 0 < numVars →
      ∃ (q N m τY τN k S : ℕ)
        (red : ThreeCNF numVars numClauses → Matrix (Fin N) (Fin m) (ZMod q)),
        Nat.Prime q ∧
        0 < m ∧
        2 * m ≤ N ∧
        N ≤ 64 * (numVars + numClauses + 1) ^ 2 ∧
        S ≤ 64 * (numVars + numClauses + 1) ^ 4 ∧
        0 < τY ∧
        k < q ∧
        2 * k ≥ m ∧
        τN ≥ 2 * τY ∧
        isCircuitReduction S red ∧
        isHighSparkReduction τY τN k red := by sorry
