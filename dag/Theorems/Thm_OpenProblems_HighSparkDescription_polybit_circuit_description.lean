import Definitions.Def_HighSparkCircuitDescription

open OpenProblems.HighSparkDescription

theorem OpenProblems.HighSparkDescription.polybit_circuit_description
    (v c N m S : ℕ) (hDim : 2 * m ≤ N)
    (hN : N ≤ 64 * (v + c + 1) ^ 2) (hS : S ≤ 64 * (v + c + 1) ^ 4) :
    Function.Injective (@encode (c * 3 * v * 2) (N * m) S (fieldWidth (v + c + 1))) ∧
    S * (3 * fieldWidth (v + c + 1)) + (N * m) * fieldWidth (v + c + 1) ≤
      31360 * (v + c + 1) ^ 5 := by sorry
