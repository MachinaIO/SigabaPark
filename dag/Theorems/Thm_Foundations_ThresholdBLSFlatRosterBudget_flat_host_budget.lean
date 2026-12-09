import Definitions.Def_Foundations_ThresholdBLSFlatRosterBudget

namespace Foundations.ThresholdBLSFlatRosterBudget
open SigabaNeo Cslib Pairing MerkleBounds ThresholdBLSLinear ThresholdBLSSource
open ThresholdBLSBudgetRules ThresholdBLSChoiceKernel ShamirRoot
variable {ι : Type} {z : ι → ℕ} (p : ι → Inputs) (I : ι → Machine) (A : ι → Machine 2)

theorem flat_host_budget (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (p i).P)) (hn : Poly z (fun i => (p i).owners))
    (hr : Poly z (fun i => (p i).rows)) (hi : Poly z (fun i => (I i).cost)) (ha : Poly z (fun i => (A i).cost)) :
    Poly z (fun i => (ThresholdBLSFlatRosterHost.machine (p i) (I i) (A i)).cost) := by
  sorry
end Foundations.ThresholdBLSFlatRosterBudget
