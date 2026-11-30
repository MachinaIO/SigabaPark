import Definitions.Def_Foundations_ChecksumSupport

open Foundations.ChecksumSupport

theorem solution {v : ℕ} (a b : Finset (Fin v))
    (hab : a ≠ b) : ¬ encode a ⊆ encode b := by
  intro h
  have hsub : a ⊆ b := by
    intro i hi
    exact Finset.inl_mem_disjSum.mp (h (Finset.inl_mem_disjSum.mpr hi))
  have hcard := Finset.card_lt_card (ssubset_of_subset_of_ne hsub hab)
  have hmax : b.card ≤ v := by simpa using Finset.card_le_univ b
  have hcheck : v - a.card ≤ v - b.card := by
    apply Nat.le_of_testBit
    intro i hi
    have hwidth : i < v.log2 + 1 := by
      by_contra! hout
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hout
      have hv := Nat.lt_log2_self (n := v)
      have hf := Nat.testBit_lt_two_pow (x := v - a.card) (i := i) (by omega)
      simp [hf] at hi
    let j : Fin (v.log2 + 1) := ⟨i, hwidth⟩
    have hj : Sum.inr j ∈ encode a := Finset.inr_mem_disjSum.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    exact (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp (h hj))).2
  omega
