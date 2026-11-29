import Definitions.Def_HighSparkCircuitDescription

open OpenProblems.HighSparkDescription

theorem solution
    (v c N m S : ℕ) (hDim : 2 * m ≤ N)
    (hN : N ≤ 64 * (v + c + 1) ^ 2) (hS : S ≤ 64 * (v + c + 1) ^ 4) :
    Function.Injective (@encode (c * 3 * v * 2) (N * m) S (fieldWidth (v + c + 1))) ∧
    S * (3 * fieldWidth (v + c + 1)) + (N * m) * fieldWidth (v + c + 1) ≤
      31360 * (v + c + 1) ^ 5 := by
  let n := v + c + 1
  change N ≤ 64 * n ^ 2 at hN
  change S ≤ 64 * n ^ 4 at hS
  change Function.Injective (@encode (c * 3 * v * 2) (N * m) S (fieldWidth n)) ∧ _
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hlog : n < 2 ^ (n.log2 + 1) := (Nat.log2_lt (by omega)).mp (by omega)
  have hcap : 64 * n ^ 4 ≤ 2 ^ fieldWidth n := by
    unfold fieldWidth
    rw [pow_add, Nat.mul_comm 4, pow_mul]
    exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hlog.le 4)
  have hc : c ≤ n := by dsimp [n]; omega
  have hv : v ≤ n := by dsimp [n]; omega
  have hn2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by decide)
  have hone : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
  constructor
  · apply encode_injective
    · omega
    · have prod := Nat.mul_le_mul hc hv
      calc c * 3 * v * 2 = 6 * (c * v) := by ring
           _ ≤ 6 * (n * n) := Nat.mul_le_mul_left 6 prod
           _ ≤ 64 * n ^ 4 := by rw [← sq]; omega
           _ ≤ _ := hcap
    · exact hS.trans hcap
  · have hm : m ≤ 32 * n ^ 2 := by omega
    have ho : N * m ≤ 2048 * n ^ 4 := by
      calc N * m ≤ (64 * n ^ 2) * (32 * n ^ 2) := Nat.mul_le_mul hN hm
           _ = _ := by ring
    have hw : fieldWidth n ≤ 14 * n := by
      unfold fieldWidth
      have := Nat.log2_le_self n
      omega
    change S * (3 * fieldWidth n) + (N * m) * fieldWidth n ≤ 31360 * n ^ 5
    calc S * (3 * fieldWidth n) + N * m * fieldWidth n = (3 * S + N * m) * fieldWidth n := by ring
         _ ≤ (2240 * n ^ 4) * (14 * n) := Nat.mul_le_mul (by omega) hw
         _ = _ := by ring
