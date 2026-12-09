import Definitions.Def_Foundations_Impl_SchnorrID_Eav

open SigabaNeo Foundations

theorem Foundations.SchnorrID.sim_wrapper :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig), P.Valid →
      2 ^ ℓ ≤ P.q → SchnorrID.Laws P p ℓ t impl → SchnorrID.SimWrapper P p ℓ t impl K e := by
  sorry
