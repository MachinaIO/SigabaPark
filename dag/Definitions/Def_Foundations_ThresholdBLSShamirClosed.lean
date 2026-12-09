import Definitions.Def_Foundations_ThresholdBLSShamirTransfer
import Definitions.Def_Foundations_ThresholdBLSFlatRosterBudget

/-! Theorem 22.4 with one ordinary BLS machine for every outcome of the original selector.
The same reduction attains the game bound and a uniform polynomial cost. -/
namespace Foundations.ThresholdBLSShamirClosed
open SigabaNeo Cslib Pairing MerkleBounds ThresholdBLSLinear ThresholdBLSSource Probability.PMF
open ThresholdBLSShamirShape ThresholdBLSBudgetRules
structure Inputs where
  P : Certified.Params
  cap : Limits
  adv : Adversary
  x : W
  rounds : ℕ
def size (i : Inputs) := ThresholdBLSScalarBudget.size i.P+i.cap.roster+i.cap.dimension+i.adv.select.cost+i.adv.attack.cost+i.x.length+i.rounds
noncomputable def reduced (i : Inputs) := ThresholdBLSShamirTransfer.reducer i.P i.adv i.cap i.x i.rounds
theorem budget : Poly size (fun i => (reduced i).cost) := by
  have hp : Poly size (fun i => ThresholdBLSScalarBudget.size i.P) := linear (by intro i;unfold size;omega)
  have hn : Poly size (fun i => i.cap.roster) := linear (by intro i;unfold size;omega)
  have hd : Poly size (fun i => i.cap.dimension) := linear (by intro i;unfold size;omega)
  have hs : Poly size (fun i => i.adv.select.cost) := linear (by intro i;unfold size;omega)
  have ha : Poly size (fun i => i.adv.attack.cost) := linear (by intro i;unfold size;omega)
  have hx : Poly size (fun i => i.x.length) := linear (by intro i;unfold size;omega)
  have ht : Poly size Inputs.rounds := linear (by intro i;unfold size;omega)
  let p := fun i : Inputs => shape i.P i.cap
  let G := fun i : Inputs => ThresholdBLSFlatInstall.groupedI i.P i.cap i.adv i.x i.rounds
  have g : Poly size (fun i => (G i).cost) := ThresholdBLSGroupedBudget.install p _ _ _ hp hn hd hn ht hs hx
  have flat := actual (s:=fun i : Inputs => ThresholdBLSFlatView.machine (G i).time) (ThresholdBLSFlatView.budget _ (time g))
  exact ThresholdBLSFlatRosterBudget.host p _ _ hp hn hn (GenericThresholdSig.KeyGenTape.seqCost g flat) ha
theorem endpoint : ∃ C e : ℕ,∀ (i : Inputs) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W) (Q : ℕ),
    (reduced i).cost≤C*(size i+1)^e ∧ ThresholdBLSCoins.survival i.rounds ^ i.cap.dimension *
      prob (ThresholdBLSShamirSource.experiment i.P code i.adv i.cap i.x Q) (BLSMarking.eligible Q) ≤
      prob (BLSForgery.experiment i.P code Q (reduced i)) (BLSMarking.eligible Q) := by
  obtain ⟨c,e,h⟩ := budget
  exact ⟨c,e,fun i _ _ _ code Q => ⟨h i,ThresholdBLSShamirTransfer.game i.P code i.adv i.cap i.x i.rounds Q⟩⟩
end Foundations.ThresholdBLSShamirClosed
