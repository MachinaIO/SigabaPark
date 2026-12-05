import Definitions.Def_Foundations_ThresholdBLSKernelLayout

open Foundations Foundations.ThresholdBLSKernelLayout
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes
open ThresholdBLSGroupedKernel ThresholdBLSPackedKernel ThresholdSpanTape ThresholdBLSSelection
open RSAHashStages RSAHashWires ShamirRoot
variable {m n d q : ℕ}

variable [Fact q.Prime] (counts : Fin n → ℕ) (M : Row counts → Linear q d)

theorem solution (w : ℕ) (solver : Machine) (decode : List Bool → Option (Fin d → ZMod q))
    (law : ∀ rs : Fin (ThresholdBLSGroupReply.order counts).length → Equation q d,
      (solver.run (encodeTuple [dense w rs])).map decode =
        PMF.pure (ThresholdSpanEliminate.solve (List.ofFn rs)))
    (J : Finset (Fin n)) (denied : ¬ThresholdSpanSharing.accepts M (ThresholdBLSSpan.rows Sigma.fst J)) :
    ∃ u,(((ThresholdBLSKernelLayout.prepare counts M w).andThenLin solver).run (List.ofFn fun i => decide (i∈J))).map decode =
      PMF.pure (some u) ∧ ∀ i : Row counts,i.1∈J → M i (1,u)=0 := by
  exact Foundations.ThresholdBLSKernelLayout.installed counts M w solver decode law J denied
