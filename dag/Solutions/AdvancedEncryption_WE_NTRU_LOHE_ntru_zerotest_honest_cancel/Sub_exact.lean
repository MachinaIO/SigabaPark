import Definitions.Def_WE_NTRU_LOHE

open AdvancedEncryption.WE.NTRULOHE

theorem solution
    (R : Type*) [CommRing R] (N : ℕ) (f fInv h z : R) (w g x : Fin N → R)
    (hf : f * fInv = 1) (hwx : ∑ i : Fin N, w i * x i = 0) :
    ntruZeroTest (ntruZeroTestKey h f)
      (ntruLinearEval w (fun i => ntruEnc fInv z (g i) (x i))) =
    h * (∑ i : Fin N, w i * g i) := by
  simp only [ntruZeroTest, ntruZeroTestKey, ntruLinearEval, ntruEnc]
  calc
    (h * f) * (∑ i : Fin N, w i * ((g i + z * x i) * fInv))
        = ∑ i : Fin N, (h * f) * (w i * ((g i + z * x i) * fInv)) := by
          rw [Finset.mul_sum]
    _ = ∑ i : Fin N, (h * (w i * g i) + (h * z) * (w i * x i)) := by
          apply Finset.sum_congr rfl
          intro i _
          calc
            (h * f) * (w i * ((g i + z * x i) * fInv))
                = (h * (w i * g i) + (h * z) * (w i * x i)) * (f * fInv) := by ring
            _ = (h * (w i * g i) + (h * z) * (w i * x i)) * 1 := by rw [hf]
            _ = h * (w i * g i) + (h * z) * (w i * x i) := by ring
    _ = (∑ i : Fin N, h * (w i * g i)) + (∑ i : Fin N, (h * z) * (w i * x i)) := by
          rw [Finset.sum_add_distrib]
    _ = h * (∑ i : Fin N, w i * g i) + (h * z) * (∑ i : Fin N, w i * x i) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = h * (∑ i : Fin N, w i * g i) + (h * z) * 0 := by
          rw [hwx]
    _ = h * (∑ i : Fin N, w i * g i) := by
          ring
