import Definitions.Def_Foundations_ThresholdBLSRosterBudget

open Foundations Foundations.ThresholdBLSRosterBudget
open SigabaNeo Cslib Turing Pairing MerkleBounds GQCost ShamirRoot ThresholdBLSBudgetRules
open ThresholdBLSRowTape ThresholdBLSTwistPorts RSAHashStages RSAHashWires
variable {ι : Type} {z : ι → ℕ}
variable (P : ι → Certified.Params) (n t : ι → ℕ) (A : ι → Machine) (x : ι → List Bool)
open ThresholdBLSRosterRoutes Yao.PrepWriter Cascade.PacketRoute

theorem solution (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) (ht : Poly z t)
    (hA : Poly z (fun i => (A i).cost)) (hx : Poly z (fun i => (x i).length)) :
    Poly z (fun i => (ThresholdBLSRosterRuntime.machine (P i) (n i) (t i) (A i) (x i)).cost) := by
  exact Foundations.ThresholdBLSRosterBudget.runtime P n t A x hp hn ht hA hx
