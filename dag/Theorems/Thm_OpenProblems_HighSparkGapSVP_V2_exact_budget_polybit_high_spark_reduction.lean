import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

theorem OpenProblems.HighSparkGapSVP_V2.exact_budget_polybit_high_spark_reduction (n c : ℕ) (hn : 4 ≤ n) (hc : n ≤ c)
    (hbudget : (19*c+4)*2^n ≤ 32*(n+c+1)^4+12*c+2) :
    ∃ (q N m τY τN k S : ℕ)
      (red : ThreeCNF n c → Matrix (Fin N) (Fin m) (ZMod q)),
      isPolyBitHighSparkSpec n c q N m τY τN k S red := by sorry
