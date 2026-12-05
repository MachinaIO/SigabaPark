import Definitions.Def_Foundations_CMACShiftFibre

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion HashComposeMachineView
open Foundations.CMACShiftFibre

theorem solution {n : ℕ} (r : W) (hr : r.length+1=n) (v : Block n) :
    (Finset.univ.filter (fun s => shift r s=v)).card≤2 := by
  exact Foundations.CMACShiftFibre.fibre r hr v
