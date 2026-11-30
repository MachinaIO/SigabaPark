import Definitions.Def_WE_TensorCompress

open AdvancedEncryption.WE.TensorCompress

theorem AdvancedEncryption.WE.TensorCompress.rect_yes_det_zero
    {K : Type*} [CommRing K] {d L : ℕ}
    (w : Fin L → K) (M : Fin L → Matrix (Fin d) (Fin d) K)
    (u v : Fin d → K)
    (h_yes : isRankOne u v (linComb w M))
    (A : Matrix (Fin 2) (Fin d) K) (B : Matrix (Fin d) (Fin 2) K) :
    Matrix.det (∑ j : Fin L, w j • rectCompress A B (M j)) = 0 := by
  sorry
