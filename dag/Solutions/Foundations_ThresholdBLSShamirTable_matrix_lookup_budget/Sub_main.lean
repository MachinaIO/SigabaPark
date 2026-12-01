import Definitions.Def_Foundations_ThresholdBLSShamirTable

open Foundations Foundations.ThresholdBLSShamirTable
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource
open ThresholdBLSShamirDomain SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes
variable (P : Certified.Params)

theorem solution (N D B w : ℕ) :
    (ThresholdBLSDimensionTape.machine N D B (packet P w)).cost ≤
      GGMHM.KM*(B+4*(8*(B+1)+2)+ThresholdBLSDimensionTape.size N D (w*(N*(D+1))+1)+2)^2 := by
  apply Foundations.ThresholdBLSShamirTable.budget <;> assumption
