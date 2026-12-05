import Definitions.Def_Foundations_SchnorrIDC_SimWrap
import Theorems.Thm_Foundations_SchnorrID_simRoutines_exist

open SigabaNeo Foundations

theorem solution :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig), P.Valid →
      2 ^ ℓ ≤ P.q → SchnorrID.LawsC P p ℓ t impl → SchnorrID.SimWrapperL P p ℓ t impl K e := by
  obtain ⟨Kr, er, hR⟩ := Foundations.SchnorrID.simRoutines_exist
  refine ⟨SchnorrID.wrapK * Kr, er + 1, fun P p ℓ t impl hv hcq hl => ?_⟩
  obtain ⟨m, Hf, Q, tr, hQ, hfac, htrL, htr, hruns⟩ := hR P p ℓ t hv hcq
  exact SchnorrID.simWrapperL_of_routines hl Hf tr hQ hfac htrL htr hruns
