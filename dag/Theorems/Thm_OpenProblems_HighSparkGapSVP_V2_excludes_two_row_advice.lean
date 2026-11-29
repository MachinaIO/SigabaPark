import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

theorem OpenProblems.HighSparkGapSVP_V2.excludes_two_row_advice
    {numVars numClauses q N m τY τN k S : ℕ}
    (red : ThreeCNF numVars numClauses → Matrix (Fin N) (Fin m) (ZMod q))
    (hVars : 4 ≤ numVars)
    (hSpec : isPolyBitHighSparkSpec numVars numClauses q N m τY τN k S red) :
    8 ≤ N ∧ 4 ≤ m ∧ 2 ≤ k := by sorry
