import Definitions.Def_Foundations_ThresholdBLSGroupedBudget

namespace Foundations.ThresholdBLSGroupedBudget
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing MerkleBounds ShamirRoot
open ThresholdBLSRowTape ThresholdBLSLinear ThresholdBLSSource ThresholdBLSChoiceKernel
open ThresholdBLSStackTape ThresholdBLSStackProgram ThresholdBLSSelectedArithmetic ThresholdBLSBudgetRules
variable {ι : Type} {z : ι → ℕ} (p : ι → Inputs) (t : ι → ℕ)

theorem _root_.solution (A : ι → Adversary) (x : ι → W)
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (p i).P)) (hn : Poly z (fun i => (p i).owners))
    (hd : Poly z (fun i => (p i).cols)) (hr : Poly z (fun i => (p i).rows)) (ht : Poly z t)
    (ha : Poly z (fun i => (A i).select.cost)) (hx : Poly z (fun i => (x i).length)) :
    Poly z (fun i => (ThresholdBLSSelectedInstall.machine (p i) (A i) (x i) (t i)).cost) := by
  apply Foundations.ThresholdBLSGroupedBudget.install <;> assumption
end Foundations.ThresholdBLSGroupedBudget
