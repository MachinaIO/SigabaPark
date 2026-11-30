import Definitions.Def_Foundations_Impl_SchnorrIDC_Spec

open SigabaNeo Foundations

/-- The sampling width covers the unary security prefix in the input of the simulator. -/
theorem Foundations.SchnorrID.sim_wrapperC_of_secBits_le_t :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig), p.secBits ≤ t → P.Valid →
      2 ^ ℓ ≤ P.q → SchnorrID.LawsC P p ℓ t impl → SchnorrID.SimWrapper P p ℓ t impl K e := by
  sorry
