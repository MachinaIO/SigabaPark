import Definitions.Def_Foundations_TESLA

open Foundations Foundations.TESLA 
variable {K M T : Type*}

theorem Foundations.TESLA.disclosure_sound (step : K → K) (verify : K → M → T → Bool)
    (original claimed : K) (gap now : ℕ) (p : Pending M T)
    (ha : authenticate step verify (step^[gap] original) gap now p claimed) :
    verify original p.message p.tag = true ∨ ∃ x y, x ≠ y ∧ step x = step y := by
  sorry
