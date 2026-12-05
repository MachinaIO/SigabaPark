import Definitions.Def_Foundations_SchnorrID_TwoPass

open SigabaNeo Foundations

theorem Foundations.SchnorrID.twoPass_machineC :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig), P.Valid →
      2 ^ ℓ ≤ P.q → SchnorrID.LawsC P p ℓ t impl → SchnorrID.TwoPassReductionC P p impl ℓ K e := by
  sorry
