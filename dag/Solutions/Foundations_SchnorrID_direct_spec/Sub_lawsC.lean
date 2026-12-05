import Definitions.Def_Foundations_Impl_SchnorrIDC_Spec
import Theorems.Thm_Foundations_SchnorrID_machines_existC
import Theorems.Thm_Foundations_SchnorrID_rewind_machineC

open SigabaNeo Foundations

theorem solution :
    ∃ C d K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t k : ℕ), P.Valid → 2 ^ ℓ ≤ P.q →
      P.q ≤ 2 ^ t → 2 * p.secBits + 3 ≤ ℓ →
      2 ^ (2 * p.secBits + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k →
      ∃ u : Submission (IDDirect p) DLHash.dlRegistry,
        u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [DLHash.dlPremise P k] ∧
        u.N ≤ C * (P.width + t + ℓ + p.secBits + 1) ^ d ∧
        Spec (IDDirect p) DLHash.dlRegistry u := by
  obtain ⟨C, d, hm⟩ := Foundations.SchnorrID.machines_existC
  obtain ⟨K, e, hr⟩ := Foundations.SchnorrID.rewind_machineC
  refine ⟨C, d, K, e, fun P p ℓ t k hv hcq hqt hlam hpar => ?_⟩
  obtain ⟨impl, hl, hc⟩ := hm P p ℓ t hv hcq
  exact ⟨SchnorrID.submission P p impl _ k, rfl, rfl, le_rfl,
    SchnorrID.spec_of_lawsC P p ℓ t impl _ k K e hv hcq hqt hl (hr P p ℓ t impl hv hcq hl) hlam
      hpar hc⟩
