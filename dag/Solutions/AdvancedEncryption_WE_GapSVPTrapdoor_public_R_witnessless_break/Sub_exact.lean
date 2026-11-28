import Mathlib
import Definitions.Def_WE_GapSVPTrapdoor

open scoped Matrix
open AdvancedEncryption.WE.GapSVPTrapdoor

theorem solution
    {q k m n : ℕ}
    (S0 : Matrix (Fin 1) (Fin k) (ZMod q))
    (A : Matrix (Fin k) (Fin m) (ZMod q))
    (G : Matrix (Fin k) (Fin m) (ZMod q))
    (U : Matrix (Fin k) (Fin n) (ZMod q))
    (E' : Matrix (Fin 1) (Fin n) (ZMod q))
    (mu : Matrix (Fin 1) (Fin n) (ZMod q))
    (E_small : Matrix (Fin 1) (Fin m) (ZMod q))
    (R : Matrix (Fin m) (Fin m) (ZMod q))
    (GinvU : Matrix (Fin m) (Fin n) (ZMod q))
    (C1_plain : Matrix (Fin 1) (Fin m) (ZMod q))
    (hAR : A * R = G)
    (hGU : G * GinvU = U)
    (hC1 : C1_plain = S0 * A + E_small) :
    witnesslessAttack R GinvU C1_plain (ct2 S0 U E' mu) =
      mu + E' - E_small * R * GinvU := by
  have h1 : S0 * A * R * GinvU = S0 * U := by
    calc
      S0 * A * R * GinvU
          = S0 * (A * R) * GinvU := by simp only [Matrix.mul_assoc]
      _ = S0 * G * GinvU := by rw [hAR]
      _ = S0 * (G * GinvU) := by rw [Matrix.mul_assoc]
      _ = S0 * U := by rw [hGU]
  unfold witnesslessAttack ct2
  rw [hC1, Matrix.add_mul, Matrix.add_mul, h1]
  abel
