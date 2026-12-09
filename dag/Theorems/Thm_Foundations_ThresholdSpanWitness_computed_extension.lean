import Definitions.Def_Foundations_ThresholdSpanWitness

open Foundations Foundations.ThresholdSpanWitness
open ThresholdSpanEliminate ThresholdSpanTape ThresholdSpanSharing
open PrimeShamirWords SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes
variable {q k m N : ℕ} [Fact q.Prime]

/-- Row elimination on the coalition matrix computes a hidden direction, giving a secret-preserving shear for every unqualified coalition. -/
theorem Foundations.ThresholdSpanWitness.computed_extension (M : Fin N → Linear q k) (J : Finset (Fin N)) (e : Fin m ≃ J) (hj : ¬ accepts M J) :
    ∃ u,solve (hidden (fun i => coefficients (M (e i))))=some u ∧ ∀ i : J,M i (1,u)=0 := by
  sorry
