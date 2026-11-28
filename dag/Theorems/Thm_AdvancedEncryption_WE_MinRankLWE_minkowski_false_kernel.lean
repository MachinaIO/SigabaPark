import Definitions.Def_WE_MinRankLWE

open AdvancedEncryption.WE.MinRankLWE

theorem AdvancedEncryption.WE.MinRankLWE.minkowski_false_kernel
    {q d1 L K : ℕ}
    (hq : 0 < q)
    (C : Matrix (Fin L) (Fin d1) (ZMod q))
    (hcard : q ^ d1 < (K + 1) ^ L) :
    ∃ a : Fin L → ℤ,
      a ≠ 0 ∧
      (∀ j : Fin L, |a j| ≤ (K : ℤ)) ∧
      (∀ i : Fin d1, ∑ j : Fin L, (a j : ZMod q) * C j i = 0) := by sorry
