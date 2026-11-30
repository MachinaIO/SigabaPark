import Definitions.Def_Foundations_Impl_SchnorrIDC_Spec
import Theorems.Thm_Foundations_SchnorrID_machines_existC
import Theorems.Thm_Foundations_SchnorrID_rewind_machineC
import Theorems.Thm_Foundations_SchnorrID_sim_wrapperC_of_secBits_le_t

open SigabaNeo Foundations

theorem solution :
    ∃ C d K e K' e' : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t k lamD : ℕ), P.Valid →
      2 ^ ℓ ≤ P.q → P.q * 2 ^ (p.secBits + 1) ≤ 2 ^ t → 2 * lamD + 3 ≤ ℓ →
      2 ^ (2 * lamD + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k →
      2 ^ (p.secBits + 1) * K' * (P.width + ℓ + t + 1) ^ e' ≤ 2 ^ lamD →
      ∃ u : Submission (IDEavesdrop p) DLHash.dlRegistry,
        u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [DLHash.dlPremise P k] ∧
        u.N ≤ C * (P.width + t + ℓ + p.secBits + 1) ^ d ∧
        Spec (IDEavesdrop p) DLHash.dlRegistry u := by
  obtain ⟨C, d, hm⟩ := Foundations.SchnorrID.machines_existC
  obtain ⟨K, e, hr⟩ := Foundations.SchnorrID.rewind_machineC
  obtain ⟨K', e', hs⟩ := Foundations.SchnorrID.sim_wrapperC_of_secBits_le_t
  refine ⟨C, d, K, e, K', e', fun P p ℓ t k lamD hv hcq hqt' hlamD hpar hpar' => ?_⟩
  have hqt : P.q ≤ 2 ^ t :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hqt'
  have hpow : 2 ^ (p.secBits + 1) ≤ 2 ^ t :=
    (Nat.le_mul_of_pos_left _ hv.2.1.pos).trans hqt'
  have hlen : p.secBits + 1 ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  obtain ⟨impl, hl, hc⟩ := hm P p ℓ t hv hcq
  exact ⟨SchnorrID.submissionEav P p impl _ k, rfl, rfl, le_rfl,
    SchnorrID.spec_eav_of_lawsC P p ℓ t impl _ k K e K' e' lamD hv hcq hqt hl
      (hr P p ℓ t impl hv hcq hl) (hs P p ℓ t impl (by omega) hv hcq hl) hlamD hpar hpar' hqt' hc⟩
