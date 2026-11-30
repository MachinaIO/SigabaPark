import Definitions.Def_Foundations_Impl_SchnorrIDC_EavL
import Definitions.Def_Foundations_SchnorrIDC_Machines
import Theorems.Thm_Foundations_SchnorrID_rewind_machineC
import Theorems.Thm_Foundations_SchnorrID_sim_wrapperL

open SigabaNeo Foundations

theorem solution :
    ∃ K e K' e' : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t k lamD : ℕ), P.Valid →
      2 ^ ℓ ≤ P.q → P.q * 2 ^ (p.secBits + 1) ≤ 2 ^ t → 2 * lamD + 3 ≤ ℓ →
      2 ^ (2 * lamD + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k →
      2 ^ (p.secBits + 1) * K' * (P.width + ℓ + t + p.secBits + 1) ^ e' ≤ 2 ^ lamD →
      ∃ u : Submission (IDEavesdrop p) DLHash.dlRegistry,
        u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [DLHash.dlPremise P k] ∧
        u.N ≤ SchnorrIDM.IDImpl.costCI * (P.width + t + ℓ + p.secBits + 1) ^ SchnorrIDM.IDImpl.dI ∧
        Spec (IDEavesdrop p) DLHash.dlRegistry u := by
  obtain ⟨K, e, hr⟩ := Foundations.SchnorrID.rewind_machineC
  obtain ⟨K', e', hs⟩ := Foundations.SchnorrID.sim_wrapperL
  refine ⟨K, e, K', e', fun P p ℓ t k lamD hv hcq hqt' hlamD hpar hpar' => ?_⟩
  have hqt : P.q ≤ 2 ^ t :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hqt'
  have hl := SchnorrIDM.IDImpl.lawsC (p := p) (ℓ := ℓ) (t := t) hv
  exact ⟨SchnorrID.submissionEav P p (SchnorrIDM.IDImpl.implI P p ℓ t)
    (SchnorrIDM.IDImpl.costCI * (P.width + t + ℓ + p.secBits + 1) ^ SchnorrIDM.IDImpl.dI) k, rfl, rfl, le_rfl,
    SchnorrID.spec_eav_of_lawsL P p ℓ t _ _ k K e K' e' lamD hv hcq hqt hl
      (hr P p ℓ t _ hv hcq hl) (hs P p ℓ t _ hv hcq hl) hlamD hpar hpar' hqt'
      (SchnorrIDM.IDImpl.cost_le hv)⟩
