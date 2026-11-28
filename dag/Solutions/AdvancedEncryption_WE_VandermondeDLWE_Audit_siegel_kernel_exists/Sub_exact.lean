import Definitions.Def_WE_VandermondeDLWE_Audit

theorem solution
    (m N : ℕ) (M : Matrix (Fin m) (Fin N) ℤ) (S K : ℕ)
    (hM : ∀ u : Fin m, ∀ c : Fin N, |M u c| ≤ (S : ℤ))
    (hcard : (2 * N * S * K + 1) ^ m < (K + 1) ^ N) :
    ∃ v : Fin N → ℤ, v ≠ 0 ∧ (∀ c : Fin N, |v c| ≤ (K : ℤ)) ∧
      ∀ u : Fin m, ∑ c : Fin N, M u c * v c = 0 := by
  let B : ℤ := (N * S * K : ℕ)
  have hbound : ∀ (x : Fin N → Fin (K + 1)) (u : Fin m),
      |∑ c : Fin N, M u c * ((x c : ℕ) : ℤ)| ≤ B := by
    intro x u
    calc |∑ c : Fin N, M u c * ((x c : ℕ) : ℤ)|
        ≤ ∑ c : Fin N, |M u c * ((x c : ℕ) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c : Fin N, (S : ℤ) * (K : ℤ) := by
          apply Finset.sum_le_sum
          intro c _
          have h0 : (0 : ℤ) ≤ ((x c : ℕ) : ℤ) := Int.natCast_nonneg (x c : ℕ)
          rw [abs_mul, abs_of_nonneg h0]
          have hxc : ((x c : ℕ) : ℤ) ≤ (K : ℤ) := by
            exact_mod_cast Nat.lt_succ_iff.mp (x c).isLt
          exact mul_le_mul (hM u c) hxc h0 (Int.natCast_nonneg S)
      _ = B := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B]
          push_cast
          ring
  let f : (Fin N → Fin (K + 1)) → (Fin m → Fin (2 * N * S * K + 1)) := fun x u =>
    ⟨((∑ c : Fin N, M u c * ((x c : ℕ) : ℤ)) + B).toNat, by
      have hb := abs_le.mp (hbound x u)
      have hnn : 0 ≤ (∑ c : Fin N, M u c * ((x c : ℕ) : ℤ)) + B := by
        linarith [hb.1]
      have hle : (∑ c : Fin N, M u c * ((x c : ℕ) : ℤ)) + B ≤ ((2 * N * S * K : ℕ) : ℤ) := by
        have h2B : B + B = ((2 * N * S * K : ℕ) : ℤ) := by
          simp only [B]; push_cast; ring
        linarith [hb.2]
      have hlt : (∑ c : Fin N, M u c * ((x c : ℕ) : ℤ)) + B < ((2 * N * S * K + 1 : ℕ) : ℤ) := by
        push_cast at hle ⊢; linarith
      exact (Int.toNat_lt hnn).mpr hlt⟩
  have hlt_card :
      Fintype.card (Fin m → Fin (2 * N * S * K + 1)) < Fintype.card (Fin N → Fin (K + 1)) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using hcard
  obtain ⟨x₁, x₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
  refine ⟨fun c => ((x₁ c : ℕ) : ℤ) - ((x₂ c : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro hv0
    apply hne
    funext c
    have hc : ((x₁ c : ℕ) : ℤ) - ((x₂ c : ℕ) : ℤ) = 0 := congrFun hv0 c
    have hnat : (x₁ c : ℕ) = (x₂ c : ℕ) := by omega
    exact Fin.ext hnat
  · intro c
    have h1 : ((x₁ c : ℕ) : ℤ) ≤ (K : ℤ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (x₁ c).isLt
    have h2 : ((x₂ c : ℕ) : ℤ) ≤ (K : ℤ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (x₂ c).isLt
    have h10 : (0 : ℤ) ≤ ((x₁ c : ℕ) : ℤ) := Int.natCast_nonneg (x₁ c : ℕ)
    have h20 : (0 : ℤ) ≤ ((x₂ c : ℕ) : ℤ) := Int.natCast_nonneg (x₂ c : ℕ)
    rw [abs_le]
    constructor <;> linarith
  · intro u
    have hu : f x₁ u = f x₂ u := congrFun heq u
    have hval : ((∑ c : Fin N, M u c * ((x₁ c : ℕ) : ℤ)) + B).toNat =
        ((∑ c : Fin N, M u c * ((x₂ c : ℕ) : ℤ)) + B).toNat :=
      congrArg Fin.val hu
    have hnn1 : 0 ≤ (∑ c : Fin N, M u c * ((x₁ c : ℕ) : ℤ)) + B := by
      linarith [(abs_le.mp (hbound x₁ u)).1]
    have hnn2 : 0 ≤ (∑ c : Fin N, M u c * ((x₂ c : ℕ) : ℤ)) + B := by
      linarith [(abs_le.mp (hbound x₂ u)).1]
    have hint : (∑ c : Fin N, M u c * ((x₁ c : ℕ) : ℤ)) + B =
        (∑ c : Fin N, M u c * ((x₂ c : ℕ) : ℤ)) + B := by
      have h1 := Int.toNat_of_nonneg hnn1
      have h2 := Int.toNat_of_nonneg hnn2
      omega
    have hsum : (∑ c : Fin N, M u c * ((x₁ c : ℕ) : ℤ)) =
        (∑ c : Fin N, M u c * ((x₂ c : ℕ) : ℤ)) := by
      linarith
    calc ∑ c : Fin N, M u c * (((x₁ c : ℕ) : ℤ) - ((x₂ c : ℕ) : ℤ))
        = ∑ c : Fin N, (M u c * ((x₁ c : ℕ) : ℤ) - M u c * ((x₂ c : ℕ) : ℤ)) := by
            apply Finset.sum_congr rfl; intro c _; ring
      _ = (∑ c : Fin N, M u c * ((x₁ c : ℕ) : ℤ)) - (∑ c : Fin N, M u c * ((x₂ c : ℕ) : ℤ)) :=
            Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hsum
