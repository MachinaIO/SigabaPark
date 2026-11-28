import Mathlib
import Definitions.Def_WE_GapMDCLWE

open AdvancedEncryption.WE.GapMDCLWE

theorem solution
    {q m N n : ℕ}
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (Z : Matrix (Fin m) (Fin n) (ZMod q))
    (E : Matrix (Fin N) (Fin n) ℤ)
    (w : Fin N → ℤ)
    (hw_dual : IsDualCodeword H w)
    (l : Fin n) :
    dualTest w (codeEncY H Z E) l = ((∑ i : Fin N, w i * E i l : ℤ) : ZMod q) ∧
      ∀ (B_w B_e : ℤ), (∀ i : Fin N, |w i| ≤ B_w) → (∀ i : Fin N, |E i l| ≤ B_e) →
        |∑ i : Fin N, w i * E i l| ≤ (hammingWt w : ℤ) * B_w * B_e := by
  constructor
  · unfold dualTest codeEncY
    have hcancel : ∑ i : Fin N, (w i : ZMod q) * (∑ j : Fin m, H i j * Z j l) = 0 := by
      calc
        ∑ i : Fin N, (w i : ZMod q) * (∑ j : Fin m, H i j * Z j l)
            = ∑ i : Fin N, ∑ j : Fin m, (w i : ZMod q) * (H i j * Z j l) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
        _ = ∑ j : Fin m, ∑ i : Fin N, (w i : ZMod q) * (H i j * Z j l) := by
                rw [Finset.sum_comm]
        _ = ∑ j : Fin m, (∑ i : Fin N, (w i : ZMod q) * H i j) * Z j l := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← mul_assoc]
        _ = ∑ j : Fin m, (0 : ZMod q) * Z j l := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hw_dual j]
        _ = 0 := by simp
    calc
      ∑ i : Fin N, (w i : ZMod q) * ((∑ j : Fin m, H i j * Z j l) + (E i l : ZMod q))
          = (∑ i : Fin N, (w i : ZMod q) * (∑ j : Fin m, H i j * Z j l)) +
              (∑ i : Fin N, (w i : ZMod q) * (E i l : ZMod q)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_add]
      _ = ∑ i : Fin N, (w i : ZMod q) * (E i l : ZMod q) := by
              rw [hcancel, zero_add]
      _ = ((∑ i : Fin N, w i * E i l : ℤ) : ZMod q) := by
              rw [Int.cast_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Int.cast_mul]
  · intro B_w B_e hBw hBe
    set S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => w i ≠ 0)
    have hsum_eq : ∑ i : Fin N, w i * E i l = ∑ i ∈ S, w i * E i l := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i _ hi
      have hwi : w i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hwi]
    rw [hsum_eq]
    calc
      |∑ i ∈ S, w i * E i l|
          ≤ ∑ i ∈ S, |w i * E i l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, (B_w * B_e) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hBw i) (hBe i) (abs_nonneg (E i l))
              (le_trans (abs_nonneg (w i)) (hBw i))
      _ = (S.card : ℤ) * (B_w * B_e) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (hammingWt w : ℤ) * B_w * B_e := by
            rw [← mul_assoc]
            rfl
