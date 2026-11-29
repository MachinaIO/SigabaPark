import Definitions.Def_Open_StructuredLWEHardness

open OpenProblems.StructuredLWEHardness

theorem OpenProblems.StructuredLWEHardness.linear_distinguisher_zero_advantage
    {q N m n : ℕ} [Fact (Nat.Prime q)]
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (w : Fin N → ZMod q) (col : Fin n) (B Be : ℕ)
    (hwH : ∃ j : Fin m, ∑ i : Fin N, w i * H i j ≠ 0) :
    structLWEAdv (Be := Be) H (linearDist w col B) = 0 := by sorry
