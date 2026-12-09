import Definitions.Def_Foundations_ThresholdBLSFlatRosterHost

/-! Cost of running the adaptive Shamir host with its public view and response conversion. -/
namespace Foundations.ThresholdBLSFlatRosterBudget
open SigabaNeo Cslib Pairing MerkleBounds ThresholdBLSLinear ThresholdBLSSource
open ThresholdBLSBudgetRules ThresholdBLSChoiceKernel ShamirRoot
variable {ι : Type} {z : ι → ℕ} (p : ι → Inputs) (I : ι → Machine) (A : ι → Machine 2)
theorem host (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (p i).P)) (hn : Poly z (fun i => (p i).owners))
    (hr : Poly z (fun i => (p i).rows)) (hi : Poly z (fun i => (I i).cost)) (ha : Poly z (fun i => (A i).cost)) :
    Poly z (fun i => (ThresholdBLSFlatRosterHost.machine (p i) (I i) (A i)).cost) := by
  let b := fun i => ThresholdBLSInstalled.bound (p i).P (I i)
  have hb : Poly z b := (time hi).add (((MerkleBounds.const 4).mul (g1WidthP _ hp)).add (MerkleBounds.const 2))
  let B := fun i => 4*b i+2
  have hB : Poly z B := ((MerkleBounds.const 4).mul hb).add (MerkleBounds.const 2)
  have g := ThresholdBLSScheduledReply.budget p B hp hn hr hB
  have r := GenericThresholdSig.KeyGenTape.seqCost (actual (s:=fun i => ThresholdBLSScheduledReply.machine (p i) (B i)) g)
    (ThresholdBLSFlatView.stripCost _ g)
  exact ThresholdBLSHostBudget.host _ I A _ hi ha r hp
end Foundations.ThresholdBLSFlatRosterBudget
