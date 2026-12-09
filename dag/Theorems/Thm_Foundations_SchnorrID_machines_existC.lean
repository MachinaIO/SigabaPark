import Definitions.Def_Foundations_Impl_SchnorrIDC

open SigabaNeo Foundations

theorem Foundations.SchnorrID.machines_existC :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ), P.Valid → 2 ^ ℓ ≤ P.q →
      ∃ impl : Impl ID.sig, SchnorrID.LawsC P p ℓ t impl ∧
        ID.cost impl ≤ C * (P.width + t + ℓ + p.secBits + 1) ^ d := by
  sorry
