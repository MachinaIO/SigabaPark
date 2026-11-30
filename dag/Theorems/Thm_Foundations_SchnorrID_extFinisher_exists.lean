import Definitions.Def_Foundations_SchnorrID_ClosedSim

open SigabaNeo Foundations

theorem Foundations.SchnorrID.extFinisher_exists :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (ℓ : ℕ), P.Valid → 2 ^ ℓ ≤ P.q →
      ∃ F : Machine, F.cost ≤ K * (P.width + ℓ + 1) ^ e ∧ SchnorrID.FinSpec P ℓ F := by
  sorry
