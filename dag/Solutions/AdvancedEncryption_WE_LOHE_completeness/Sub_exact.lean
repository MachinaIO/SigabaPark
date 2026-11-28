import Definitions.Def_WE_LOHE

open AdvancedEncryption.WE.LOHE

theorem solution
    {q m N n tauY B_e : ℕ}
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (Z : Matrix (Fin m) (Fin n) (ZMod q))
    (E : Matrix (Fin N) (Fin n) ℤ)
    (w : Fin N → ℤ)
    (hw_dual : InDualLattice H w)
    (hw_norm : l1Norm w ≤ tauY)
    (hE : ∀ (i : Fin N) (l : Fin n), (E i l).natAbs ≤ B_e) :
    ∀ l : Fin n,
      loheLinearEval w (loheEnc H Z E) l = ((∑ i : Fin N, w i * E i l : ℤ) : ZMod q) ∧
      (∑ i : Fin N, w i * E i l).natAbs ≤ tauY * B_e := by
  intro l
  constructor
  · unfold loheLinearEval loheEnc
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hzero : (∑ i : Fin N, (w i : ZMod q) * ∑ j : Fin m, H i j * Z j l) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      calc
        ∑ i : Fin N, (w i : ZMod q) * (H i j * Z j l)
            = ∑ i : Fin N, ((w i : ZMod q) * H i j) * Z j l := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                ring
        _ = (∑ i : Fin N, (w i : ZMod q) * H i j) * Z j l := by
                rw [← Finset.sum_mul]
        _ = 0 * Z j l := by rw [hw_dual j]
        _ = 0 := zero_mul _
    rw [hzero, zero_add, Int.cast_sum]
    simp_rw [Int.cast_mul]
  · have hcast : (((∑ i : Fin N, w i * E i l).natAbs : ℕ) : ℤ) ≤
        ((tauY * B_e : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      calc
        |∑ i : Fin N, w i * E i l|
            ≤ ∑ i : Fin N, |w i * E i l| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin N, ((w i).natAbs : ℤ) * ((E i l).natAbs : ℤ) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [abs_mul, Int.natCast_natAbs, Int.natCast_natAbs]
        _ ≤ ∑ i : Fin N, ((w i).natAbs : ℤ) * (B_e : ℤ) := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (hE i l)) (Int.natCast_nonneg _)
        _ = (∑ i : Fin N, ((w i).natAbs : ℤ)) * (B_e : ℤ) := by
              rw [← Finset.sum_mul]
        _ = ((l1Norm w : ℕ) : ℤ) * (B_e : ℤ) := by
              rw [l1Norm, Nat.cast_sum]
        _ ≤ (tauY : ℤ) * (B_e : ℤ) := by
              exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hw_norm) (Int.natCast_nonneg _)
        _ = ((tauY * B_e : ℕ) : ℤ) := by
              rw [Nat.cast_mul]
    exact Int.ofNat_le.mp hcast
