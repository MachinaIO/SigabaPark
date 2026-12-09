import Definitions.Def_Foundations_SchnorrID_LawsVoid

open SigabaNeo Foundations

theorem solution :
    ¬ (∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ), P.Valid → 2 ^ ℓ ≤ P.q →
      ∃ impl : Impl ID.sig, SchnorrID.Laws P p ℓ t impl ∧
        ID.cost impl ≤ C * (P.width + t + ℓ + p.secBits + 1) ^ d) := by
  rintro ⟨C, d, h⟩
  obtain ⟨impl, hl, -⟩ := h SchnorrID.tinyP ⟨0⟩ 1 0 SchnorrID.tinyP_valid (by decide)
  exact SchnorrID.not_laws _ _ _ _ _ hl
