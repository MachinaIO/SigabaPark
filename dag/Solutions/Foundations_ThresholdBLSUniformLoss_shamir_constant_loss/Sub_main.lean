import Definitions.Def_Foundations_ThresholdBLSUniformLoss

namespace Foundations.ThresholdBLSUniformLoss
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource Probability.PMF

theorem _root_.solution : ∃ C e : ℕ,∀ (P : Certified.Params) (cap : Limits) (A : Adversary) (x : W)
    {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W) (Q : ℕ),
    let j : ThresholdBLSShamirClosed.Inputs := ⟨P,cap,A,x,cap.dimension+1⟩
    (ThresholdBLSShamirClosed.reduced j).cost≤C*(ThresholdBLSShamirClosed.size j+1)^e ∧
    prob (ThresholdBLSShamirSource.experiment P code A cap x Q) (BLSMarking.eligible Q) ≤
      2*prob (BLSForgery.experiment P code Q (ThresholdBLSShamirClosed.reduced j)) (BLSMarking.eligible Q) := by
  apply Foundations.ThresholdBLSUniformLoss.shamir <;> assumption
end Foundations.ThresholdBLSUniformLoss
