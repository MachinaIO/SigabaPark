import Definitions.Def_WE_VandermondeDLWE_Audit

theorem solution
    (p : AdvancedEncryption.WE.Assumptions.DecomposedLWE.Params)
    (A : Matrix (Fin p.k) (Fin p.m) (ZMod p.q))
    (B : Fin p.t → Matrix (Fin p.m) (Fin p.n) ℤ)
    (s : Fin p.k → ZMod p.q)
    (e : Fin p.t → Fin p.n → ℤ)
    (v : Fin p.t → Fin p.n → ℤ)
    (hv : AdvancedEncryption.WE.VandermondeDLWE.Audit.IsRightKernel p B v) :
    AdvancedEncryption.WE.VandermondeDLWE.Audit.kernelLinearTest p
      (AdvancedEncryption.WE.VandermondeDLWE.Audit.offDiagSample p A B s e) v =
    (AdvancedEncryption.WE.VandermondeDLWE.Audit.kernelNoiseSum p e v : ZMod p.q) := by
  unfold AdvancedEncryption.WE.VandermondeDLWE.Audit.kernelLinearTest
  unfold AdvancedEncryption.WE.VandermondeDLWE.Audit.offDiagSample
  unfold AdvancedEncryption.WE.VandermondeDLWE.Audit.kernelNoiseSum
  have hsplit :
      (∑ j : Fin p.t, ∑ l : Fin p.n,
        ((∑ a : Fin p.k, ∑ u : Fin p.m, s a * A a u * (B j u l : ZMod p.q)) +
          (e j l : ZMod p.q)) * (v j l : ZMod p.q)) =
      (∑ j : Fin p.t, ∑ l : Fin p.n,
        (∑ a : Fin p.k, ∑ u : Fin p.m, s a * A a u * (B j u l : ZMod p.q)) * (v j l : ZMod p.q)) +
      (∑ j : Fin p.t, ∑ l : Fin p.n, (e j l : ZMod p.q) * (v j l : ZMod p.q)) := by
    simp only [add_mul, Finset.sum_add_distrib]
  rw [hsplit]
  have hsig :
      (∑ j : Fin p.t, ∑ l : Fin p.n,
        (∑ a : Fin p.k, ∑ u : Fin p.m, s a * A a u * (B j u l : ZMod p.q)) *
          (v j l : ZMod p.q)) = 0 := by
    have h1 :
        (∑ j : Fin p.t, ∑ l : Fin p.n,
          (∑ a : Fin p.k, ∑ u : Fin p.m, s a * A a u * (B j u l : ZMod p.q)) *
            (v j l : ZMod p.q)) =
        ∑ a : Fin p.k, ∑ u : Fin p.m,
          s a * A a u * (((∑ j : Fin p.t, ∑ l : Fin p.n, B j u l * v j l : ℤ) : ZMod p.q)) := by
      simp_rw [Finset.sum_mul, mul_assoc]
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum, mul_assoc]
    rw [h1]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro u _
    rw [hv u, Int.cast_zero, mul_zero]
  rw [hsig, zero_add]
  simp only [Int.cast_sum, Int.cast_mul]
