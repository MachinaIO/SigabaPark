import Definitions.Def_Foundations_SchnorrIDC_Machines

open SigabaNeo Foundations

theorem solution :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ), P.Valid → 2 ^ ℓ ≤ P.q →
      ∃ impl : Impl ID.sig, SchnorrID.LawsC P p ℓ t impl ∧
        ID.cost impl ≤ C * (P.width + t + ℓ + p.secBits + 1) ^ d :=
  SchnorrIDM.machines_existC
