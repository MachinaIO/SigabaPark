import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

theorem OpenProblems.HighSparkGapSVP_V2.exists_polybit_high_spark_reduction :
    ∀ (numVars numClauses : ℕ), 4 ≤ numVars → numVars ≤ numClauses →
      ∃ (q N m τY τN k S : ℕ)
        (red : ThreeCNF numVars numClauses → Matrix (Fin N) (Fin m) (ZMod q)),
        isPolyBitHighSparkSpec numVars numClauses q N m τY τN k S red := by sorry
