import Definitions.Def_Foundations_ThresholdBLSBudgetRules

open Foundations Foundations.ThresholdBLSBudgetRules
open SigabaNeo Pairing MerkleBounds GQCost RSAHashWires RSAHashStages ShamirRoot
variable {ι : Type} {z : ι → ℕ}
open ThresholdBLSRowTape
variable (P : ι → Certified.Params)

theorem solution (n w : ι → ℕ) (m : ι → Machine) (hk : Poly z (fun i => ThresholdBLSRowTape.k (P i))) (hn : Poly z n)
    (hw : Poly z w) (hm : Poly z (fun i => (m i).cost)) :
    Poly z (fun i => (ThresholdBLSRowBatch.batch (P i) (n i) (w i) (m i)).cost) := by
  exact Foundations.ThresholdBLSBudgetRules.batch P n w m hk hn hw hm
