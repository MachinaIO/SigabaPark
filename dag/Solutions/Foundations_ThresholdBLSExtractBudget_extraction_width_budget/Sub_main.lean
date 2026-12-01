import Definitions.Def_Foundations_ThresholdBLSExtractBudget

open Foundations Foundations.ThresholdBLSExtractBudget
open SigabaNeo SigabaNeo.Tape Prog SigabaNeo.Lattices.Algo Pairing MerkleBounds GQCost
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSBudgetRules ThresholdBLSRowTape
open ThresholdBLSSelectedSum SubsetSumVerifyTape
variable {ι : Type} {z : ι → ℕ}
open ThresholdBLSAccountWires ThresholdBLSExtractRoutes
open Yao.PrepWriter Cascade.PacketRoute

theorem solution (P : ι → Certified.Params) (n b : ι → ℕ)
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) (hb : Poly z b) :
    Poly z (fun i => (ThresholdBLSDynamicTail.tail (P i) (n i) (b i)).bound) := by
  exact Foundations.ThresholdBLSExtractBudget.tail P n b hp hn hb
