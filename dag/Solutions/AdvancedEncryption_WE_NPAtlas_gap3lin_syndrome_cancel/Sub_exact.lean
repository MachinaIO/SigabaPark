import Definitions.Def_WE_NPAtlas

open AdvancedEncryption.WE.NPAtlas

theorem solution
    {q k N n : ℕ}
    (HA : Matrix (Fin k) (Fin N) (ZMod q))
    (A : Matrix (Fin N) (Fin n) (ZMod q))
    (α : ZMod q)
    (x s : Fin n → ZMod q)
    (eYes eEnc : Fin N → ZMod q)
    (hHA : isParityCheck HA A) :
    HA.mulVec (gap3linCipher α (A.mulVec x + eYes) A s eEnc) =
      α • HA.mulVec eYes + HA.mulVec eEnc := by
  unfold isParityCheck at hHA
  have hmul : ∀ (v : Fin n → ZMod q) (i : Fin k),
      ∑ j : Fin N, HA i j * (∑ l : Fin n, A j l * v l) = 0 := by
    intro v i
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l _
    have hEntry : ∑ j : Fin N, HA i j * A j l = 0 := by
      have h0 : (HA * A) i l = 0 := by
        rw [hHA]
        rfl
      exact h0
    calc
      ∑ j : Fin N, HA i j * (A j l * v l)
          = ∑ j : Fin N, (HA i j * A j l) * v l := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              ring
      _ = (∑ j : Fin N, HA i j * A j l) * v l := by
              rw [← Finset.sum_mul]
      _ = 0 * v l := by rw [hEntry]
      _ = 0 := zero_mul _
  ext i
  unfold gap3linCipher
  change ∑ j : Fin N, HA i j *
      (α * ((∑ l : Fin n, A j l * x l) + eYes j) + (∑ l : Fin n, A j l * s l) + eEnc j) =
    α * (∑ j : Fin N, HA i j * eYes j) + ∑ j : Fin N, HA i j * eEnc j
  calc
    ∑ j : Fin N, HA i j *
        (α * ((∑ l : Fin n, A j l * x l) + eYes j) + (∑ l : Fin n, A j l * s l) + eEnc j)
        = ∑ j : Fin N, (α * (HA i j * (∑ l : Fin n, A j l * x l)) + α * (HA i j * eYes j) +
            HA i j * (∑ l : Fin n, A j l * s l) + HA i j * eEnc j) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            ring
    _ = (∑ j : Fin N, α * (HA i j * (∑ l : Fin n, A j l * x l))) +
        (∑ j : Fin N, α * (HA i j * eYes j)) +
        (∑ j : Fin N, HA i j * (∑ l : Fin n, A j l * s l)) +
        (∑ j : Fin N, HA i j * eEnc j) := by
            simp only [Finset.sum_add_distrib]
    _ = α * (∑ j : Fin N, HA i j * (∑ l : Fin n, A j l * x l)) +
        α * (∑ j : Fin N, HA i j * eYes j) +
        (∑ j : Fin N, HA i j * (∑ l : Fin n, A j l * s l)) +
        (∑ j : Fin N, HA i j * eEnc j) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = α * 0 + α * (∑ j : Fin N, HA i j * eYes j) + 0 + (∑ j : Fin N, HA i j * eEnc j) := by
            rw [hmul x i, hmul s i]
    _ = α * (∑ j : Fin N, HA i j * eYes j) + ∑ j : Fin N, HA i j * eEnc j := by
            ring
