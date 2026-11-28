import Mathlib
import Definitions.Def_WE_GapMDCLWE

open AdvancedEncryption.WE.GapMDCLWE

theorem solution
    {q m N : ℕ}
    (hq : 0 < q)
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (K : ℕ)
    (hcard : q ^ m < (K + 1) ^ N) :
    ∃ w : Fin N → ℤ, w ≠ 0 ∧ (∀ i : Fin N, |w i| ≤ (K : ℤ)) ∧ IsDualCodeword H w := by
  haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let f : (Fin N → Fin (K + 1)) → (Fin m → ZMod q) :=
    fun x j => ∑ i : Fin N, (((x i).val : ℤ) : ZMod q) * H i j
  have hlt : Fintype.card (Fin m → ZMod q) < Fintype.card (Fin N → Fin (K + 1)) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact hcard
  obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  refine ⟨fun i => ((x i).val : ℤ) - ((y i).val : ℤ), ?_, ?_, ?_⟩
  · intro hw0
    apply hxy
    funext i
    apply Fin.ext
    have hi : ((x i).val : ℤ) - ((y i).val : ℤ) = 0 := congr_fun hw0 i
    omega
  · intro i
    have hx0 : (0 : ℤ) ≤ ((x i).val : ℤ) := Nat.cast_nonneg _
    have hy0 : (0 : ℤ) ≤ ((y i).val : ℤ) := Nat.cast_nonneg _
    have hxK : ((x i).val : ℤ) ≤ (K : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (x i).isLt
    have hyK : ((y i).val : ℤ) ≤ (K : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (y i).isLt
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · intro j
    have hfj : f x j = f y j := congr_fun hfxy j
    calc
      ∑ i : Fin N, ((((x i).val : ℤ) - ((y i).val : ℤ) : ℤ) : ZMod q) * H i j
          = ∑ i : Fin N, ((((x i).val : ℤ) : ZMod q) * H i j -
              (((y i).val : ℤ) : ZMod q) * H i j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Int.cast_sub, sub_mul]
      _ = (∑ i : Fin N, (((x i).val : ℤ) : ZMod q) * H i j) -
            (∑ i : Fin N, (((y i).val : ℤ) : ZMod q) * H i j) := by
              rw [Finset.sum_sub_distrib]
      _ = f x j - f y j := rfl
      _ = 0 := sub_eq_zero.mpr hfj
