import Definitions.Def_Foundations_Impl_SchnorrID_Direct

open SigabaNeo Foundations

theorem Foundations.SchnorrID.rewind_machine :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig), P.Valid →
      2 ^ ℓ ≤ P.q → SchnorrID.Laws P p ℓ t impl → SchnorrID.RewindReduction P p ℓ impl K e := by
  sorry
