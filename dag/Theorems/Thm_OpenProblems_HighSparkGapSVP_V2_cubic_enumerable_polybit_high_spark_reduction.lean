import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

theorem OpenProblems.HighSparkGapSVP_V2.cubic_enumerable_polybit_high_spark_reduction (n c : ℕ) (hn : 4 ≤ n) (hc : n ≤ c)
    (hvars : 2^n ≤ (n+c+1)^3) :
    ∃ (q N m τY τN k S : ℕ)
      (red : ThreeCNF n c → Matrix (Fin N) (Fin m) (ZMod q)),
      isPolyBitHighSparkSpec n c q N m τY τN k S red := by sorry
