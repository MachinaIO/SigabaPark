import Definitions.Def_Foundations_ThresholdBLSGroupedBudget
import Definitions.Def_Foundations_ThresholdBLSGroupedTransfer

/-! Theorem 22.17 for the grouped span-program BLS construction, with the first stage
choosing its own dimensions, coalition and state, and one width-polynomial ordinary forger. -/
namespace Foundations.ThresholdBLSGroupedClosed
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource MerkleBounds Probability.PMF
structure Inputs where
  span : ThresholdBLSChoiceKernel.Inputs
  adv : Adversary
  input : W
  rounds : ℕ
def size (i : Inputs) := ThresholdBLSChoiceKernel.size i.span+i.adv.select.cost+i.adv.attack.cost+i.input.length+i.rounds
noncomputable def reduced (i : Inputs) := ThresholdBLSGroupedTransfer.reducer i.span i.adv i.input i.rounds
theorem budget : Poly size (fun i => (reduced i).cost) := by
  have hp : Poly size (fun i => ThresholdBLSScalarBudget.size i.span.P) := linear (by intro i;unfold size ThresholdBLSChoiceKernel.size;omega)
  have hn : Poly size (fun i => i.span.owners) := linear (by intro i;unfold size ThresholdBLSChoiceKernel.size;omega)
  have hd : Poly size (fun i => i.span.cols) := linear (by intro i;unfold size ThresholdBLSChoiceKernel.size;omega)
  have hr : Poly size (fun i => i.span.rows) := linear (by intro i;unfold size ThresholdBLSChoiceKernel.size;omega)
  have hs : Poly size (fun i => i.adv.select.cost) := linear (by intro i;unfold size;omega)
  have ha : Poly size (fun i => i.adv.attack.cost) := linear (by intro i;unfold size;omega)
  have hx : Poly size (fun i => i.input.length) := linear (by intro i;unfold size;omega)
  have ht : Poly size Inputs.rounds := linear (by intro i;unfold size;omega)
  exact ThresholdBLSSelectedHost.budget Inputs.span _ _ hp hn hr
    (ThresholdBLSGroupedBudget.install Inputs.span _ _ _ hp hn hd hr ht hs hx) ha
theorem endpoint : ∃ C e : ℕ,∀ (i : Inputs) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W) (Q : ℕ),
    (reduced i).cost≤C*(size i+1)^e ∧ ThresholdBLSCoins.survival i.rounds ^ i.span.cols *
      prob (ThresholdBLSGroupedSource.experiment i.span.P code i.span.counts i.span.mat i.adv
        (ThresholdBLSGroupedTrial.limits i.span) i.span.rows i.input Q) (BLSMarking.eligible Q) ≤
      prob (BLSForgery.experiment i.span.P code Q (reduced i)) (BLSMarking.eligible Q) := by
  obtain ⟨c,e,h⟩ := budget
  exact ⟨c,e,fun i _ _ _ code Q => ⟨h i,ThresholdBLSGroupedTransfer.game i.span code i.adv i.input i.rounds Q⟩⟩
end Foundations.ThresholdBLSGroupedClosed
