import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

theorem OpenProblems.HighSparkGapSVP_V2.dense_variable_polybit_high_spark_reduction (n c : ℕ) (hn : 4 ≤ n) (hc : n ≤ c)
    (hvars : (n+c+1)^2 < 2^n) :
    ∃ (q N m τY τN k S : ℕ)
      (red : ThreeCNF n c → Matrix (Fin N) (Fin m) (ZMod q)),
      isPolyBitHighSparkSpec n c q N m τY τN k S red := by sorry
