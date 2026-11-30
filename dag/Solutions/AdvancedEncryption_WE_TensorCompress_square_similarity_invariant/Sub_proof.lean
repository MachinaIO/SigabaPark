import Definitions.Def_WE_TensorCompress

open AdvancedEncryption.WE.TensorCompress

theorem solution
    {K : Type*} [CommRing K] {d : ℕ}
    (A Ainv B Binv M₁ M₂ M₂inv : Matrix (Fin d) (Fin d) K)
    (hA : A * Ainv = 1) (hB : B * Binv = 1) (hM₂ : M₂ * M₂inv = 1) :
    squareAction A B M₁ * (Binv * M₂inv * Ainv) = A * (M₁ * M₂inv) * Ainv ∧
      squareAction A B M₂ * (Binv * M₂inv * Ainv) = 1 := by
  unfold squareAction
  constructor
  · calc
      A * M₁ * B * (Binv * M₂inv * Ainv)
          = A * M₁ * (B * Binv) * M₂inv * Ainv := by simp only [Matrix.mul_assoc]
      _ = A * M₁ * 1 * M₂inv * Ainv := by rw [hB]
      _ = A * (M₁ * M₂inv) * Ainv := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  · calc
      A * M₂ * B * (Binv * M₂inv * Ainv)
          = A * (M₂ * (B * Binv) * M₂inv) * Ainv := by simp only [Matrix.mul_assoc]
      _ = A * (M₂ * M₂inv) * Ainv := by rw [hB, Matrix.mul_one]
      _ = A * Ainv := by rw [hM₂, Matrix.mul_one]
      _ = 1 := hA
