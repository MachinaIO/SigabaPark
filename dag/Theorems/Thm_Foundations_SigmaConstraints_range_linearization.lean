import Definitions.Def_Foundations_SigmaConstraints

open Foundations.SigmaConstraints
variable {F : Type} [Field F]

/-- Section 20.4.1. A binary expansion is equivalent to the linear constraints on auxiliary encrypted digits, their shared randomizer and the reconstructed field element. -/
theorem Foundations.SigmaConstraints.range_linearization {d : ℕ} (r : F) (u e b : Fin d → F) (x : F)
    (openings : ∀ i, e i=u i*r+b i) :
    ((∀ i,b i=0 ∨ b i=1) ∧ x=∑ i, (2:F)^i.val*b i) ↔
    ∃ t : Fin d → F, (∀ i,r*b i=t i ∧ e i*b i=u i*t i+b i) ∧
      x=∑ i, (2:F)^i.val*b i := by
  sorry
