import Definitions.Def_Foundations_SigmaSelection

open Cslib Foundations.SigmaSelection
open scoped ENNReal
variable {I O : Type} [Fintype I] [Nonempty I] [DecidableEq I]
open SigabaNeo Foundations

/-- Theorems 19.22–19.23, witness-independence step. A uniformly indexed witness independent of the transcript differs from a valid output index with the exact one-minus-inverse-cardinality factor. -/
theorem solution (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (wi : SigmaProtocol.WitnessIndependent R p J) (A : Machine 2) (y : R.Y)
    (w : I → R.X) (valid : ∀ i,R.rel (w i) y) (i₀ : I) (pick : List Bool → Option I) :
    trial (fun i => SigmaProtocol.wiOutput R p J A (w i) y) pick false true =
      ((SigmaProtocol.wiOutput R p J A (w i₀) y).map (fun o => (pick o).isSome) true) *
        (1-(Fintype.card I : ℝ≥0∞)⁻¹) := by
  exact active_separation R p J wi A y w valid i₀ pick
