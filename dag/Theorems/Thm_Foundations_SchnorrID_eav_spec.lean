import Definitions.Def_Foundations_Impl_SchnorrID_Eav

open SigabaNeo Foundations

theorem Foundations.SchnorrID.eav_spec :
    ∃ C d K e K' e' : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t k lamD : ℕ), P.Valid →
      2 ^ ℓ ≤ P.q → P.q * 2 ^ (p.secBits + 1) ≤ 2 ^ t → 2 * lamD + 3 ≤ ℓ →
      2 ^ (2 * lamD + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k →
      2 ^ (p.secBits + 1) * K' * (P.width + ℓ + t + 1) ^ e' ≤ 2 ^ lamD →
      ∃ u : Submission (IDEavesdrop p) DLHash.dlRegistry,
        u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [DLHash.dlPremise P k] ∧
        u.N ≤ C * (P.width + t + ℓ + p.secBits + 1) ^ d ∧
        Spec (IDEavesdrop p) DLHash.dlRegistry u := by
  sorry
