import Definitions.Def_WE_TensorCompress

open AdvancedEncryption.WE.TensorCompress

theorem AdvancedEncryption.WE.TensorCompress.square_similarity_invariant
    {K : Type*} [CommRing K] {d : ℕ}
    (A Ainv B Binv M₁ M₂ M₂inv : Matrix (Fin d) (Fin d) K)
    (hA : A * Ainv = 1) (hB : B * Binv = 1) (hM₂ : M₂ * M₂inv = 1) :
    squareAction A B M₁ * (Binv * M₂inv * Ainv) = A * (M₁ * M₂inv) * Ainv ∧
      squareAction A B M₂ * (Binv * M₂inv * Ainv) = 1 := by
  sorry
