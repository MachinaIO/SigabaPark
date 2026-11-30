import Definitions.Def_Foundations_Impl_SchnorrID

open SigabaNeo Foundations

theorem Foundations.SchnorrID.machines_exist :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ), P.Valid → 2 ^ ℓ ≤ P.q →
      ∃ impl : Impl ID.sig, SchnorrID.Laws P p ℓ t impl ∧
        ID.cost impl ≤ C * (P.width + t + ℓ + p.secBits + 1) ^ d := by
  sorry
