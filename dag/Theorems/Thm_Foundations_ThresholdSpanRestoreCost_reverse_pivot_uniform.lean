import Definitions.Def_Foundations_ThresholdSpanRestoreCost

open Foundations Foundations.ThresholdSpanRestoreCost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashWires RSAHashStages MerkleBounds GQCost ShamirRoot CurveField
open ThresholdSpanRestoreTape
open ThresholdSpanMatrixPass (get)

/-- Uniform constants bound the complete back-substitution step, including runtime dot product, by a polynomial in prime bit width and number of variables. -/
theorem Foundations.ThresholdSpanRestoreCost.reverse_pivot_uniform : ∃ K e : ℕ,∀ i : Foundations.ThresholdSpanRestoreCost.Inputs,(ThresholdSpanRestoreTape.machine i.q i.j).bound≤K*(Foundations.ThresholdSpanRestoreCost.size i+1)^e := by
  sorry
