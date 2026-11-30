import Definitions.Def_WE_TensorCompress

open AdvancedEncryption.WE.TensorCompress

theorem AdvancedEncryption.WE.TensorCompress.jacobian_left_kernel_on_yes
    {K : Type*} [CommRing K] {d L : ℕ}
    (w : Fin L → K) (M : Fin L → Matrix (Fin d) (Fin d) K)
    (u v : Fin d → K)
    (h_yes : isRankOne u v (linComb w M))
    (A dA : Matrix (Fin 2) (Fin d) K) (B dB : Matrix (Fin d) (Fin 2) K) :
    adj2Trace
      (∑ j : Fin L, w j • rectCompress A B (M j))
      (∑ j : Fin L, w j • (rectCompress dA B (M j) + rectCompress A dB (M j))) = 0 := by
  sorry
