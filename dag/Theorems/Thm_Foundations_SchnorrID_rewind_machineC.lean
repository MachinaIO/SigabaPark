import Definitions.Def_Foundations_Impl_SchnorrIDC_Spec

open SigabaNeo Foundations

theorem Foundations.SchnorrID.rewind_machineC :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig), P.Valid →
      2 ^ ℓ ≤ P.q → SchnorrID.LawsC P p ℓ t impl → SchnorrID.RewindReductionC P p ℓ impl K e := by
  sorry
