import Definitions.Def_Foundations_Impl_SchnorrID_Direct

open SigabaNeo Foundations

theorem Foundations.SchnorrID.direct_spec :
    ∃ C d K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t k : ℕ), P.Valid → 2 ^ ℓ ≤ P.q →
      P.q ≤ 2 ^ t → 2 * p.secBits + 3 ≤ ℓ →
      2 ^ (2 * p.secBits + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k →
      ∃ u : Submission (IDDirect p) DLHash.dlRegistry,
        u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [DLHash.dlPremise P k] ∧
        u.N ≤ C * (P.width + t + ℓ + p.secBits + 1) ^ d ∧
        Spec (IDDirect p) DLHash.dlRegistry u := by
  sorry
