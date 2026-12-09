import Theorems.Thm_Foundations_CoinLog_twoPass_pipeline
import Theorems.Thm_Foundations_SchnorrID_twoPassClosed_exists

open SigabaNeo Foundations

theorem solution :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig), P.Valid →
      2 ^ ℓ ≤ P.q → SchnorrID.LawsC P p ℓ t impl → SchnorrID.TwoPassReductionC P p impl ℓ K e := by
  obtain ⟨Kx, hX⟩ := Foundations.CoinLog.twoPass_pipeline
  obtain ⟨Ky, ey, hY⟩ := Foundations.SchnorrID.twoPassClosed_exists
  refine ⟨Kx * Ky, ey, fun P p ℓ t impl hv hq hl A => ?_⟩
  obtain ⟨k, n, N, stop, T, F, hcost, hlaw⟩ := hY P p ℓ t impl hv hq hl A
  obtain ⟨B, hB, hrun⟩ := hX k n N stop T F
  refine ⟨B, ?_, fun α hα w => ?_⟩
  · calc B.cost ≤ Kx * (Machine.ofPTM N T).cost * F.cost := hB
      _ = Kx * ((Machine.ofPTM N T).cost * F.cost) := by rw [mul_assoc]
      _ ≤ Kx * (Ky * A.cost * (P.width + ℓ + 1) ^ ey) := Nat.mul_le_mul_left _ hcost
      _ = Kx * Ky * A.cost * (P.width + ℓ + 1) ^ ey := by ring
  · rw [hrun]
    exact hlaw α hα w
