import Definitions.Def_Foundations_ThresholdBLSShamirTable

open Foundations Foundations.ThresholdBLSShamirTable
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource
open ThresholdBLSShamirDomain SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes
variable (P : Certified.Params)

theorem solution (N D B w : ℕ) (c : Choice) (hn : c.n≤N) (hd : c.d≤D) (hb : c.word.length≤B) :
    (ThresholdBLSDimensionTape.machine N D B (packet P w)).run c.word=PMF.pure (packet P w c.n c.d) := by
  apply Foundations.ThresholdBLSShamirTable.on_choice <;> assumption
