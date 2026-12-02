import Definitions.Def_WE_EncryptorVerifier

theorem solution
    {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    (r : Fin (n + 2) → K) :
    ∃ z : Fin (n + 2) → K, (∃ i, z i ≠ 0) ∧ ∑ i : Fin (n + 2), r i * z i = 0 := by
  classical
  let i0 : Fin (n + 2) := ⟨0, Nat.zero_lt_succ (n + 1)⟩
  let i1 : Fin (n + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    exact Nat.zero_ne_one hv
  have h10 : i1 ≠ i0 := h01.symm
  by_cases h0 : r i0 = 0
  · refine ⟨fun i => if i = i0 then (1 : K) else 0, ?_, ?_⟩
    · refine ⟨i0, ?_⟩
      dsimp only
      rw [if_pos rfl]
      exact one_ne_zero
    · refine Finset.sum_eq_zero fun i _ => ?_
      dsimp only
      by_cases hi : i = i0
      · subst hi
        rw [if_pos rfl, h0, zero_mul]
      · rw [if_neg hi, mul_zero]
  · refine ⟨fun i => if i = i0 then -r i1 else if i = i1 then r i0 else 0, ?_, ?_⟩
    · refine ⟨i1, ?_⟩
      dsimp only
      rw [if_neg h10, if_pos rfl]
      exact h0
    · have hsum :
          ∑ i : Fin (n + 2), r i * (if i = i0 then -r i1 else if i = i1 then r i0 else 0) =
            ∑ i : Fin (n + 2),
              ((if i = i0 then r i0 * (-r i1) else 0) +
                (if i = i1 then r i1 * r i0 else 0)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi0 : i = i0
        · subst hi0
          rw [if_pos rfl, if_pos rfl, if_neg h01, add_zero]
        · by_cases hi1 : i = i1
          · subst hi1
            rw [if_neg h10, if_pos rfl, if_neg h10, if_pos rfl, zero_add]
          · rw [if_neg hi0, if_neg hi1, if_neg hi0, if_neg hi1, mul_zero, add_zero]
      rw [hsum, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
