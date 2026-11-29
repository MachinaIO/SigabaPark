import Definitions.Def_Open_StructuredLWEHardness_V3

open OpenProblems.StructuredLWEHardness_V3

theorem solution
    (H : Matrix (Fin 128) (Fin 64) (ZMod 769))
    (hcol : ∀ j : Fin 64, ∑ i : Fin 128, H i j = 0) :
    ¬ isL2DualAttackFree H 1 := by
  intro h
  have hbound := h (fun _ : Fin 128 => (1 : ℤ))
    ⟨0, by decide⟩
    (by
      intro j
      simpa using hcol j)
  have hnorm : l2NormSq (fun _ : Fin 128 => (1 : ℤ)) = 128 := by
    simp [l2NormSq]
  rw [hnorm] at hbound
  omega
