import Mathlib
import Definitions.Def_WE_GapSVPTrapdoor

open scoped Matrix
open AdvancedEncryption.WE.GapSVPTrapdoor

theorem solution
    {q k m d n : ℕ}
    (S_aug : Matrix (Fin d) (Fin k) (ZMod q))
    (S0 : Matrix (Fin 1) (Fin k) (ZMod q))
    (A : Matrix (Fin k) (Fin m) (ZMod q))
    (G : Matrix (Fin k) (Fin m) (ZMod q))
    (B : Matrix (Fin d) (Fin d) (ZMod q))
    (E : Matrix (Fin d) (Fin m) (ZMod q))
    (U : Matrix (Fin k) (Fin n) (ZMod q))
    (E' : Matrix (Fin 1) (Fin n) (ZMod q))
    (mu : Matrix (Fin 1) (Fin n) (ZMod q))
    (V : Matrix (Fin d) (Fin 1) (ZMod q))
    (R : Matrix (Fin m) (Fin m) (ZMod q))
    (GinvU : Matrix (Fin m) (Fin n) (ZMod q))
    (hAR : A * R = G)
    (hGU : G * GinvU = U)
    (hVS : Vᵀ * S_aug = S0) :
    decResidual V R GinvU (ct1 S_aug A B E) (ct2 S0 U E' mu) =
      mu + E' - (B * V)ᵀ * E * R * GinvU := by
  have h1 : Vᵀ * (S_aug * A) * R * GinvU = S0 * U := by
    calc
      Vᵀ * (S_aug * A) * R * GinvU
          = (Vᵀ * S_aug) * (A * R) * GinvU := by simp only [Matrix.mul_assoc]
      _ = S0 * G * GinvU := by rw [hVS, hAR]
      _ = S0 * (G * GinvU) := by rw [Matrix.mul_assoc]
      _ = S0 * U := by rw [hGU]
  have h2 : Vᵀ * (Bᵀ * E) * R * GinvU = (B * V)ᵀ * E * R * GinvU := by
    calc
      Vᵀ * (Bᵀ * E) * R * GinvU
          = (Vᵀ * Bᵀ) * E * R * GinvU := by simp only [Matrix.mul_assoc]
      _ = (B * V)ᵀ * E * R * GinvU := by rw [← Matrix.transpose_mul]
  unfold decResidual ct1 ct2
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, h1, h2]
  abel
