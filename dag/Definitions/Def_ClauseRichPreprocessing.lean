import Definitions.Def_Open_HighSparkGapSVP_V2

namespace OpenProblems.HighSparkGapSVP_V2

/-- The given ordered triple occurs as an input clause. -/
abbrev orderedClausePresent {n c : ℕ} (φ : ThreeCNF n c) (row : Fin 3 → Fin n × Bool) : Prop :=
  ∃ j, φ j = row

end OpenProblems.HighSparkGapSVP_V2

namespace OpenProblems.ClauseRich

/-- A positive integral multiplier normalizes any positive rational radius a/b at most H
to common bounds 2H and 8H. Choosing floor(H*b/a)+1 also handles exact divisibility. -/
theorem normalize_radius (a b H : ℕ) (ha : 0 < a) (hb : 0 < b) (hH : a ≤ H*b) :
    ∃ K : ℕ, 0 < K ∧ (∀ y : ℕ, y*b ≤ a → K*y ≤ 2*H) ∧
      (∀ z : ℕ, 8*a ≤ z*b → 8*H ≤ K*z) := by
  let K := H*b/a+1
  have hm := Nat.mod_add_div (H*b) a
  have hr := Nat.mod_lt (H*b) ha
  have h1 : H*b ≤ K*a := by
    dsimp [K]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (H*b/a)]
    omega
  have h2 : K*a ≤ 2*(H*b) := by
    dsimp [K]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (H*b/a)]
    omega
  refine ⟨K, by exact Nat.zero_lt_succ _, ?_, ?_⟩
  · intro y hy
    apply Nat.le_of_mul_le_mul_right ?_ hb
    calc
      K*y*b = K*(y*b) := by ring
      _ ≤ K*a := Nat.mul_le_mul_left _ hy
      _ ≤ 2*(H*b) := h2
      _ = 2*H*b := by ring
  · intro z hz
    apply Nat.le_of_mul_le_mul_right ?_ hb
    calc
      8*H*b = 8*(H*b) := by ring
      _ ≤ 8*(K*a) := Nat.mul_le_mul_left _ h1
      _ = K*(8*a) := by ring
      _ ≤ K*(z*b) := Nat.mul_le_mul_left _ hz
      _ = K*z*b := by ring

end OpenProblems.ClauseRich
