import Definitions.Def_Open_StructuredLWEHardness

open OpenProblems.StructuredLWEHardness

theorem OpenProblems.StructuredLWEHardness.high_spark_nonlinear_lwe_hardness :
    ∀ (q m Be τN B : ℕ) [Fact (Nat.Prime q)]
      (H : Matrix (Fin (2 * m)) (Fin m) (ZMod q))
      (C : DistCircuit (2 * m) 4 (m * m)),
      64 ≤ m → 1 ≤ Be → 4 * τN * Be < q →
      hasSparkGt H (m / 2) → isGapSVPNo H τN →
      structLWEAdv (Be := Be) H (evalDistCircuit B C) ≤ (1 / 4 : ℚ) := by sorry
