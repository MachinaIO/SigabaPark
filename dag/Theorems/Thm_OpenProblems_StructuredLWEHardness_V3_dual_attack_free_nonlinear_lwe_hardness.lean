import Definitions.Def_Open_StructuredLWEHardness_V3

open OpenProblems.StructuredLWEHardness_V3

theorem OpenProblems.StructuredLWEHardness_V3.dual_attack_free_nonlinear_lwe_hardness :
    ∀ (q m Be B : ℕ) [Fact (Nat.Prime q)]
      (H : Matrix (Fin (2 * m)) (Fin m) (ZMod q))
      (C : DistCircuit (2 * m) 4 (m * m)),
      64 ≤ m → 1 ≤ Be → 4 * Be < q →
      hasSparkGt H (m / 2) → isL2DualAttackFree H Be →
      structLWEAdv (Be := Be) H (evalDistCircuit B C) ≤ (1 / 4 : ℚ) := by sorry
