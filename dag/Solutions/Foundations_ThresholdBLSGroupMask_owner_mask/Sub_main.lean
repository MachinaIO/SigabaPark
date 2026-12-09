import Definitions.Def_Foundations_ThresholdBLSGroupMask

open Foundations
open Foundations.ThresholdBLSGroupMask
open SigabaNeo Cslib ThresholdBLSSelection
variable {N : ℕ} (counts : Fin N → ℕ)

theorem solution (b : Fin N → Bool) : (machine counts).run (List.ofFn b)=
    PMF.pure (List.ofFn fun i => b (ThresholdBLSGroupReply.row counts i).1) := by
  apply Foundations.ThresholdBLSGroupMask.run <;> assumption
