import Definitions.Def_Foundations_ThresholdBLSUniformLoss

namespace Foundations.ThresholdBLSUniformLoss
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource Probability.PMF

theorem _root_.solution : ∃ C e : ℕ,∀ (i : ThresholdBLSChoiceKernel.Inputs) (A : Adversary) (x : W)
    {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W) (Q : ℕ),
    let j : ThresholdBLSGroupedClosed.Inputs := ⟨i,A,x,i.cols+1⟩
    (ThresholdBLSGroupedClosed.reduced j).cost≤C*(ThresholdBLSGroupedClosed.size j+1)^e ∧
    prob (ThresholdBLSGroupedSource.experiment i.P code i.counts i.mat A (ThresholdBLSGroupedTrial.limits i) i.rows x Q)
      (BLSMarking.eligible Q) ≤ 2*prob (BLSForgery.experiment i.P code Q (ThresholdBLSGroupedClosed.reduced j)) (BLSMarking.eligible Q) := by
  apply Foundations.ThresholdBLSUniformLoss.grouped <;> assumption
end Foundations.ThresholdBLSUniformLoss
