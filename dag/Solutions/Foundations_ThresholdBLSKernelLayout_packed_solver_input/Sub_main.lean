import Definitions.Def_Foundations_ThresholdBLSKernelLayout

open Foundations Foundations.ThresholdBLSKernelLayout
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes
open ThresholdBLSGroupedKernel ThresholdBLSPackedKernel ThresholdSpanTape ThresholdBLSSelection
open RSAHashStages RSAHashWires ShamirRoot
variable {m n d q : ℕ}

variable [Fact q.Prime] (counts : Fin n → ℕ) (M : Row counts → Linear q d)

theorem solution (J : Finset (Fin n)) (w : ℕ) :
    (ThresholdBLSKernelLayout.prepare counts M w).run (List.ofFn fun i => decide (i∈J)) =
      PMF.pure (encodeTuple [dense w (atRow counts M J)]) := by
  exact Foundations.ThresholdBLSKernelLayout.launch counts M J w
