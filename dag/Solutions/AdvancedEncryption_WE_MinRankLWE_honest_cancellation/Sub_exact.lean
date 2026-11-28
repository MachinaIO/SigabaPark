import Definitions.Def_WE_MinRankLWE

open AdvancedEncryption.WE.MinRankLWE

theorem solution
    {q k n d1 d2 L : ℕ}
    (A : Matrix (Fin k) (Fin n) (ZMod q))
    (M : Fin L → Matrix (Fin d1) (Fin d2) (ZMod q))
    (S : Matrix (Fin d1) (Fin k) (ZMod q))
    (r : Fin d2 → ZMod q)
    (E_X : Matrix (Fin d1) (Fin n) ℤ)
    (E_Y : Matrix (Fin L) (Fin n) ℤ)
    (a : Fin L → ZMod q)
    (u : Fin d1 → ZMod q)
    (v : Fin d2 → ZMod q)
    (c : ZMod q)
    (hw : IsRankOneWitness M a u v)
    (hc : c = ∑ b : Fin d2, v b * r b)
    (l : Fin n) :
    linearTest a (fun i => c * u i) (encX A S E_X) (encY A M S r E_Y) l =
      (∑ j : Fin L, a j * (E_Y j l : ZMod q)) -
        c * (∑ i : Fin d1, u i * (E_X i l : ZMod q)) := by
  have hsig :
      (∑ j : Fin L, a j * (∑ i : Fin d1, mrVec M r j i * (∑ t : Fin k, S i t * A t l))) =
      ∑ i : Fin d1, (c * u i) * (∑ t : Fin k, S i t * A t l) := by
    calc
      ∑ j : Fin L, a j * (∑ i : Fin d1, mrVec M r j i * (∑ t : Fin k, S i t * A t l))
          = ∑ j : Fin L, ∑ i : Fin d1, a j * (mrVec M r j i * (∑ t : Fin k, S i t * A t l)) := by
            simp_rw [Finset.mul_sum]
      _ = ∑ i : Fin d1, ∑ j : Fin L, a j * (mrVec M r j i * (∑ t : Fin k, S i t * A t l)) := by
            rw [Finset.sum_comm]
      _ = ∑ i : Fin d1, (∑ j : Fin L, a j * mrVec M r j i) * (∑ t : Fin k, S i t * A t l) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = ∑ i : Fin d1, (c * u i) * (∑ t : Fin k, S i t * A t l) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            calc
              ∑ j : Fin L, a j * mrVec M r j i
                  = ∑ j : Fin L, ∑ b : Fin d2, a j * (M j i b * r b) := by
                    simp_rw [mrVec, Finset.mul_sum]
              _ = ∑ b : Fin d2, ∑ j : Fin L, a j * (M j i b * r b) := by
                    rw [Finset.sum_comm]
              _ = ∑ b : Fin d2, (∑ j : Fin L, a j * M j i b) * r b := by
                    refine Finset.sum_congr rfl fun b _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    ring
              _ = ∑ b : Fin d2, (u i * v b) * r b := by
                    refine Finset.sum_congr rfl fun b _ => ?_
                    rw [hw i b]
              _ = (∑ b : Fin d2, v b * r b) * u i := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun b _ => ?_
                    ring
              _ = c * u i := by
                    rw [← hc]
  simp only [linearTest, encX, encY]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsig]
  have hX :
      ∑ i : Fin d1, (c * u i) * (E_X i l : ZMod q) =
      c * ∑ i : Fin d1, u i * (E_X i l : ZMod q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hX]
  ring
