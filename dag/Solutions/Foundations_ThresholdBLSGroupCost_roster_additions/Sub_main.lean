import Definitions.Def_Foundations_ThresholdBLSGroupCost

open Foundations
open Foundations.ThresholdBLSGroupCost
open Pairing ThresholdBLSLinear ThresholdBLSEmbedding
variable {G : Type}
variable (P : Certified.Params)
variable {I R : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]

theorem solution (mat : I → ThresholdSpanSharing.Form (F P) R) (pk : W) (u r : R) (rows : List I) :
    (rows.map (fun i => (row P mat pk u r i).1))=rows.map (ThresholdBLSTwistWire.commit P mat pk u r) ∧
    (rows.map (fun i => (row P mat pk u r i).2)).sum≤rows.length*(4*(P.val.q.log2+1)+1) := by
  apply Foundations.ThresholdBLSGroupCost.roster <;> assumption
