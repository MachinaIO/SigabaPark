import Definitions.Def_WE_MinRankLWE

open AdvancedEncryption.WE.MinRankLWE

theorem solution
    {q k d1 d2 L : ℕ}
    (M : Fin L → Matrix (Fin d1) (Fin d2) (ZMod q))
    (S : Matrix (Fin d1) (Fin k) (ZMod q))
    (r : Fin d2 → ZMod q)
    (a : Fin L → ZMod q)
    (w : Fin d1 → ZMod q)
    (hS : LinearIndependent (ZMod q) S)
    (hzero : ∀ t : Fin k, signalLinComb M S r a w t = 0) :
    ∀ i : Fin d1, ∑ j : Fin L, a j * (∑ b : Fin d2, M j i b * r b) = w i := by
  have hcomb : ∑ i : Fin d1, ((∑ j : Fin L, a j * mrVec M r j i) - w i) • S i = 0 := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hrew :
        ∑ i : Fin d1, ((∑ j : Fin L, a j * mrVec M r j i) - w i) * S i t =
        signalLinComb M S r a w t := by
      simp only [signalLinComb]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      calc
        ∑ i : Fin d1, (∑ j : Fin L, a j * mrVec M r j i) * S i t
            = ∑ i : Fin d1, ∑ j : Fin L, a j * (mrVec M r j i * S i t) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
        _ = ∑ j : Fin L, ∑ i : Fin d1, a j * (mrVec M r j i * S i t) := by
              rw [Finset.sum_comm]
        _ = ∑ j : Fin L, a j * (∑ i : Fin d1, mrVec M r j i * S i t) := by
              simp_rw [Finset.mul_sum]
    rw [hrew, hzero t]
  intro i
  have hi := Fintype.linearIndependent_iff.mp hS
    (fun i => (∑ j : Fin L, a j * mrVec M r j i) - w i) hcomb i
  simpa only [mrVec] using sub_eq_zero.mp hi
