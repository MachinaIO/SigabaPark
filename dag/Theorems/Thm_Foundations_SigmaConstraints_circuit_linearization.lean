import Definitions.Def_Foundations_SigmaConstraints

open Foundations.SigmaConstraints
variable {F : Type} [Field F]

/-- Section 20.2.1. For any gate-indexed family with auxiliary encryptions, all multiplication constraints hold exactly when the linear replacement admits a witness extension. -/
theorem Foundations.SigmaConstraints.circuit_linearization {I : Type} (u v e r x y z : I → F) (rest : Prop)
    (openings : ∀ i, Enc (u i) (v i) (e i) (r i) (x i)) :
    (rest ∧ ∀ i, z i=x i*y i) ↔
      ∃ temp : I → F, rest ∧ ∀ i, v i*y i=temp i ∧ e i*y i=u i*temp i+z i := by
  sorry
