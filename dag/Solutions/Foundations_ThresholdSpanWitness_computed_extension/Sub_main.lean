import Definitions.Def_Foundations_ThresholdSpanWitness

open Foundations Foundations.ThresholdSpanWitness
open ThresholdSpanEliminate ThresholdSpanTape ThresholdSpanSharing
open PrimeShamirWords SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes
variable {q k m N : ℕ} [Fact q.Prime]

theorem solution (M : Fin N → Linear q k) (J : Finset (Fin N)) (e : Fin m ≃ J) (hj : ¬ accepts M J) :
    ∃ u,solve (hidden (fun i => coefficients (M (e i))))=some u ∧ ∀ i : J,M i (1,u)=0 :=
  Foundations.ThresholdSpanWitness.extension M J e hj
