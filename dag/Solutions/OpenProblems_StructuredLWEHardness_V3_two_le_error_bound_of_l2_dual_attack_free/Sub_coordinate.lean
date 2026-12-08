import Definitions.Def_Open_StructuredLWEHardness_V3

open OpenProblems.StructuredLWEHardness_V3

theorem solution {q N m Be : ℕ} (hq : 0 < q) (i : Fin N)
    (H : Matrix (Fin N) (Fin m) (ZMod q)) (h : isL2DualAttackFree H Be) : 2 ≤ Be := by
  let w : Fin N → ℤ := fun k => if k = i then (q : ℤ) else 0
  have hnon : ∃ k, w k ≠ 0 := ⟨i, by simp [w, Nat.ne_of_gt hq]⟩
  have hker : ∀ j, ∑ k, (w k : ZMod q) * H k j = 0 := by
    intro j
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i <;> simp [w, hk]
  have hnorm : l2NormSq w = q ^ 2 := by
    unfold l2NormSq
    rw [Finset.sum_eq_single i]
    · simp [w]
    · intro k _ hk
      simp [w, hk]
    · simp
  have hb := h w hnon hker
  rw [hnorm] at hb
  by_contra! hlt
  interval_cases Be <;> nlinarith [Nat.mul_pos hq hq]
