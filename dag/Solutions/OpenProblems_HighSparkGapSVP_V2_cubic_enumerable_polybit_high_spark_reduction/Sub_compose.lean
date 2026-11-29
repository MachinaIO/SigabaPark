import Theorems.Thm_OpenProblems_HighSparkGapSVP_V2_exact_budget_polybit_high_spark_reduction

open OpenProblems.HighSparkGapSVP_V2

theorem solution (n c : ℕ) (hn : 4 ≤ n) (hc : n ≤ c)
    (hvars : 2^n ≤ (n+c+1)^3) :
    ∃ (q N m τY τN k S : ℕ)
      (red : ThreeCNF n c → Matrix (Fin N) (Fin m) (ZMod q)),
      isPolyBitHighSparkSpec n c q N m τY τN k S red := by
  apply exact_budget_polybit_high_spark_reduction n c hn hc
  let L := n+c+1
  have hcoeff : 19*c+4 ≤ 32*L := by dsimp [L]; omega
  calc
    (19*c+4)*2^n ≤ (32*L)*L^3 := Nat.mul_le_mul hcoeff hvars
    _ = 32*(n+c+1)^4 := by dsimp [L]; ring
    _ ≤ _ := by omega
