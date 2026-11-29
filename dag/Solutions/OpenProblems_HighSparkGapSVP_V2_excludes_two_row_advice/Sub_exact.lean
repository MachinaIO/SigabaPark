import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

theorem solution
    {numVars numClauses q N m τY τN k S : ℕ}
    (red : ThreeCNF numVars numClauses → Matrix (Fin N) (Fin m) (ZMod q))
    (hVars : 4 ≤ numVars)
    (hSpec : isPolyBitHighSparkSpec numVars numClauses q N m τY τN k S red) :
    8 ≤ N ∧ 4 ≤ m ∧ 2 ≤ k := by
  rcases hSpec with ⟨_, _, hvm, h2mN, _, _, _, _, _, _, h2km, _, _⟩
  omega
