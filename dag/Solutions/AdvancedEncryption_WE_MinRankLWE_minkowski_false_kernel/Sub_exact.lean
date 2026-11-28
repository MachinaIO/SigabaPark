import Definitions.Def_WE_MinRankLWE

open AdvancedEncryption.WE.MinRankLWE

theorem solution
    {q d1 L K : ℕ}
    (hq : 0 < q)
    (C : Matrix (Fin L) (Fin d1) (ZMod q))
    (hcard : q ^ d1 < (K + 1) ^ L) :
    ∃ a : Fin L → ℤ,
      a ≠ 0 ∧
      (∀ j : Fin L, |a j| ≤ (K : ℤ)) ∧
      (∀ i : Fin d1, ∑ j : Fin L, (a j : ZMod q) * C j i = 0) := by
  haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let f : (Fin L → Fin (K + 1)) → (Fin d1 → ZMod q) :=
    fun x i => ∑ j : Fin L, ((x j : ℕ) : ZMod q) * C j i
  have hlt : Fintype.card (Fin d1 → ZMod q) < Fintype.card (Fin L → Fin (K + 1)) := by
    simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using hcard
  obtain ⟨x, y, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  refine ⟨fun j => ((x j : ℕ) : ℤ) - ((y j : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro h0
    apply hne
    funext j
    have hj : ((x j : ℕ) : ℤ) - ((y j : ℕ) : ℤ) = 0 := congr_fun h0 j
    have hnat : (x j : ℕ) = (y j : ℕ) := by omega
    exact Fin.ext hnat
  · intro j
    have hx : ((x j : ℕ) : ℤ) ≤ (K : ℤ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (x j).isLt)
    have hy : ((y j : ℕ) : ℤ) ≤ (K : ℤ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (y j).isLt)
    have hx0 : (0 : ℤ) ≤ ((x j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hy0 : (0 : ℤ) ≤ ((y j : ℕ) : ℤ) := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro i
    have hi : f x i = f y i := congr_fun hfeq i
    have hsub :
        ∑ j : Fin L, ((((x j : ℕ) : ℤ) - ((y j : ℕ) : ℤ) : ℤ) : ZMod q) * C j i =
        f x i - f y i := by
      simp only [f, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, hi, sub_self]
