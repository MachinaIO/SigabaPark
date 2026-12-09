import Definitions.Def_Foundations_ThresholdSpanPackedAffine

open Foundations Foundations.ThresholdSpanPackedAffine
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashStages RSAHashWires ShamirRoot
open PrimeShamirTapeSchemes (pack)
open ThresholdSpanMatrixPass (get)
variable {q n : ℕ} [Fact q.Prime]

/-- The packed tape computes the inner product of two runtime field vectors when supplied a zero accumulator. -/
theorem Foundations.ThresholdSpanPackedAffine.packed_inner_product (b : ℕ) (hb : 2*q≤2^b) (a c : Fin n → ZMod q) :
    (dot q b n).run (encodeTuple [pack b a,pack b (fun _ : Fin n => (0 : ZMod q)),pack b c]) =
      PMF.pure (toBits b (ThresholdSpanEliminate.dot a c).val) := by
  sorry
