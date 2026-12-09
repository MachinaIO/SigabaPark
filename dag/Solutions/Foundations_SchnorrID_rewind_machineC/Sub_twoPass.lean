import Definitions.Def_Foundations_SchnorrID_TwoPass
import Theorems.Thm_Foundations_SchnorrID_twoPass_machineC

open SigabaNeo Foundations

theorem solution :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig), P.Valid →
      2 ^ ℓ ≤ P.q → SchnorrID.LawsC P p ℓ t impl → SchnorrID.RewindReductionC P p ℓ impl K e := by
  obtain ⟨K, e, h⟩ := Foundations.SchnorrID.twoPass_machineC
  exact ⟨K, e, fun P p ℓ t impl hv hcq hl =>
    SchnorrID.rewindReductionC_of_twoPass hl (h P p ℓ t impl hv hcq hl)⟩
