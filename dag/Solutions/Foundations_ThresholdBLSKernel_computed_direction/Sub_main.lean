import Definitions.Def_Foundations_ThresholdBLSKernel

open Foundations
open Foundations.ThresholdBLSKernel
open Pairing ThresholdBLSLinear
variable (P : Certified.Params) {d : ℕ}

theorem solution {N : ℕ} (mat : Fin N → Form P (d:=d)) (J : Finset (Fin N))
    (denied : ¬ThresholdSpanSharing.accepts mat J) (i : Fin N) (hi : i∈J) :
    let fs := ((List.finRange N).filter (fun j => decide (j∈J))).map mat
    ThresholdBLSEmbedding.slope P mat (direction P fs) i=0 := by
  apply Foundations.ThresholdBLSKernel.hidden <;> assumption
