import Definitions.Def_Foundations_Impl_SchnorrIDC_EavL
import Definitions.Def_Foundations_SchnorrIDC_Machines

open SigabaNeo Foundations

theorem Foundations.SchnorrID.eav_specL :
    ∃ K e K' e' : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t k lamD : ℕ), P.Valid →
      2 ^ ℓ ≤ P.q → P.q * 2 ^ (p.secBits + 1) ≤ 2 ^ t → 2 * lamD + 3 ≤ ℓ →
      2 ^ (2 * lamD + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k →
      2 ^ (p.secBits + 1) * K' * (P.width + ℓ + t + p.secBits + 1) ^ e' ≤ 2 ^ lamD →
      ∃ u : Submission (IDEavesdrop p) DLHash.dlRegistry,
        u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [DLHash.dlPremise P k] ∧
        u.N ≤ SchnorrIDM.IDImpl.costCI * (P.width + t + ℓ + p.secBits + 1) ^ SchnorrIDM.IDImpl.dI ∧
        Spec (IDEavesdrop p) DLHash.dlRegistry u := by
  sorry
