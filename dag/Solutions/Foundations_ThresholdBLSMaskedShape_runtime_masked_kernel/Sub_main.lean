import Definitions.Def_Foundations_ThresholdBLSMaskedShape

open Foundations Foundations.ThresholdBLSMaskedShape
open SigabaNeo SigabaNeo.Tape.Prog Cslib ThresholdBLSSelection ThresholdSpanTape
open ThresholdBLSGroupReply ThresholdBLSGroupedKernel ThresholdBLSRectangularKernel ThresholdBLSShapePacket
variable {q D R N n d : ℕ} [Fact q.Prime]
variable (c : (n d : ℕ) → Fin n → ℕ) (M : (n d : ℕ) → Row (c n d) → Linear q d)

theorem solution (J : Finset (Fin n)) (deny : ¬ThresholdSpanSharing.accepts (M n d) (ThresholdBLSSpan.rows Sigma.fst J))
    (hd : d≤D) (hr : (List.ofFn (c n d)).sum≤R) :
    ∃ u : Fin D → ZMod q,((ThresholdBLSDenseFilter.machine q D R).run (encodeTuple [
      ThresholdBLSPadMask.padded R (rows c n d J),ThresholdBLSKernelLayout.dense (CurveField.W q) (matrix c M n d D R)])).map
        (ThresholdSpanCompleteSolver.decode q D)=PMF.pure (some u) ∧
      ∀ i : Row (c n d),i.1∈J → M n d i (1,restrict hd u)=0 := by
  exact Foundations.ThresholdBLSMaskedShape.solve c M J deny hd hr
