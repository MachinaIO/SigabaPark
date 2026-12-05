import Definitions.Def_Foundations_TargetDigestLoss

open Foundations Foundations.TargetDigestGame RandomizedDigestSign
variable {Q : ℕ} {R D : Type} [Fintype R] [Fintype D] [Nonempty R] [Nonempty D]
variable (A : R → Driver Q) (H : W → W → W) (S : R → Fin Q → W → W) (V : R → W → W → Bool) (salt : D → W)

theorem solution (hQ : 0 < Q) :
    let den : ℚ := Fintype.card R * Fintype.card D * Fintype.card (Fin Q → D)
    let real := ∑ r, ∑ z : D × (Fin Q → D), bit (realEvent A H S V salt r z.2)
    let sig := ∑ r, ∑ z : D × (Fin Q → D), bit (sigEvent A H S V salt r z.2)
    let tcr := ∑ r, ∑ j, ∑ z : D × (Fin Q → D), bit (hashWin (A r) H (S r) (salt ∘ z.2) j (salt z.1))
    (real : ℚ)/den ≤ (sig : ℚ)/den + Q*((tcr : ℚ)/(Q*den)) := by
  exact Foundations.TargetDigestGame.advantage A H S V salt hQ
