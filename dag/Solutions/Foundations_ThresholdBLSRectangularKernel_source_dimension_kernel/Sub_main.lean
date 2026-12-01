import Definitions.Def_Foundations_ThresholdBLSRectangularKernel

open Foundations Foundations.ThresholdBLSRectangularKernel
open SigabaNeo SigabaNeo.Tape.Prog Cslib ThresholdBLSSelection ThresholdSpanTape
open ThresholdBLSGroupedKernel ThresholdSpanEliminate ThresholdBLSShapePacket
variable {q d D R n : ℕ} [Fact q.Prime]
variable (counts : Fin n → ℕ) (M : Row counts → Linear q d)

theorem solution (J : Finset (Fin n)) (denied : ¬ThresholdSpanSharing.accepts M (ThresholdBLSSpan.rows Sigma.fst J))
    (hD : d≤D) (hR : (List.ofFn counts).sum≤R) :
    ∃ u : Fin D → ZMod q,((ThresholdSpanCompleteSolver.machine q D R).M.run
      (encodeTuple [ThresholdBLSKernelLayout.dense (CurveField.W q) (rowAt D (ThresholdBLSPackedKernel.rows counts M J) (R:=R))])).map
        (ThresholdSpanCompleteSolver.decode q D)=PMF.pure (some u) ∧
      ∀ i : Row counts,i.1∈J → M i (1,restrict hD u)=0 := by
  exact Foundations.ThresholdBLSRectangularKernel.solved counts M J denied hD hR
