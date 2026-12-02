import Definitions.Def_WE_EncryptorVerifier

open AdvancedEncryption.WE.EncryptorVerifier

theorem solution
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k m : ℕ}
    (v : Fin (m + 1) → K) (hv : ∃ j0 : Fin (m + 1), v j0 ≠ 0) :
    Fintype.card { R : Matrix (Fin k) (Fin (m + 1)) K // foldedEval R v = 0 } =
      (Fintype.card K) ^ (k * m) := by
  rcases hv with ⟨j0, hj0⟩
  have hsum_erase :
      ∀ (f : Fin (m + 1) → K),
        ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))).erase j0, f j =
          ∑ s : { j : Fin (m + 1) // j ≠ j0 }, f s.1 := by
    intro f
    refine Finset.sum_bij
      (fun j hj => (⟨j, Finset.ne_of_mem_erase hj⟩ : { j : Fin (m + 1) // j ≠ j0 }))
      ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ h
      exact congrArg Subtype.val h
    · intro s _
      exact ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ s.1⟩, rfl⟩
    · intro j hj
      rfl
  let mkMat (g : Fin k → { j : Fin (m + 1) // j ≠ j0 } → K) : Matrix (Fin k) (Fin (m + 1)) K :=
    fun t j =>
      if h : j = j0 then
        -(v j0)⁻¹ * ∑ s : { j : Fin (m + 1) // j ≠ j0 }, g t s * v s.1
      else
        g t ⟨j, h⟩
  have hmk : ∀ g, foldedEval (mkMat g) v = 0 := by
    intro g
    funext t
    change ∑ j : Fin (m + 1), mkMat g t j * v j = 0
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1))) (fun j => mkMat g t j * v j)
      (Finset.mem_univ j0)]
    have hhead :
        mkMat g t j0 * v j0 =
          -(∑ s : { j : Fin (m + 1) // j ≠ j0 }, g t s * v s.1) := by
      dsimp only [mkMat]
      rw [dif_pos rfl]
      calc
        (-(v j0)⁻¹ * ∑ s : { j : Fin (m + 1) // j ≠ j0 }, g t s * v s.1) * v j0
            = -(((v j0)⁻¹ * v j0) * ∑ s : { j : Fin (m + 1) // j ≠ j0 }, g t s * v s.1) := by ring
        _ = -(1 * ∑ s : { j : Fin (m + 1) // j ≠ j0 }, g t s * v s.1) := by rw [inv_mul_cancel₀ hj0]
        _ = -(∑ s : { j : Fin (m + 1) // j ≠ j0 }, g t s * v s.1) := by rw [one_mul]
    have htail :
        ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))).erase j0, mkMat g t j * v j =
          ∑ s : { j : Fin (m + 1) // j ≠ j0 }, g t s * v s.1 := by
      rw [hsum_erase (fun j => mkMat g t j * v j)]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [mkMat]
      rw [dif_neg s.2]
    rw [hhead, htail]
    ring
  let e :
      { R : Matrix (Fin k) (Fin (m + 1)) K // foldedEval R v = 0 } ≃
        (Fin k → { j : Fin (m + 1) // j ≠ j0 } → K) :=
    { toFun := fun R t s => R.1 t s.1
      invFun := fun g => ⟨mkMat g, hmk g⟩
      left_inv := by
        rintro ⟨R, hR⟩
        apply Subtype.ext
        funext t j
        by_cases h : j = j0
        · rw [h]
          dsimp only [mkMat]
          rw [dif_pos rfl]
          have ht : ∑ i : Fin (m + 1), R t i * v i = 0 := congrFun hR t
          rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1))) (fun i => R t i * v i)
            (Finset.mem_univ j0)] at ht
          rw [hsum_erase (fun i => R t i * v i)] at ht
          have hneg : R t j0 * v j0 = -(∑ s : { j : Fin (m + 1) // j ≠ j0 }, R t s.1 * v s.1) :=
            eq_neg_of_add_eq_zero_left ht
          calc
            -(v j0)⁻¹ * ∑ s : { j : Fin (m + 1) // j ≠ j0 }, R t s.1 * v s.1
                = (v j0)⁻¹ * (-(∑ s : { j : Fin (m + 1) // j ≠ j0 }, R t s.1 * v s.1)) := by ring
            _ = (v j0)⁻¹ * (R t j0 * v j0) := by rw [← hneg]
            _ = ((v j0)⁻¹ * v j0) * R t j0 := by ring
            _ = 1 * R t j0 := by rw [inv_mul_cancel₀ hj0]
            _ = R t j0 := by rw [one_mul]
        · dsimp only [mkMat]
          rw [dif_neg h]
      right_inv := by
        intro g
        funext t s
        dsimp only [mkMat]
        rw [dif_neg s.2] }
  have hcard : Fintype.card { j : Fin (m + 1) // j ≠ j0 } = m := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ j0),
      Finset.card_univ, Fintype.card_fin]
    exact Nat.add_sub_cancel m 1
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, hcard,
    ← pow_mul, mul_comm]
