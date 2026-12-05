import Definitions.Def_Foundations_VerificationSelectorReduction

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib
open VerificationReplay (W Signed)
open VerificationCapture (Cursor wire)
open VerificationSelectorState (State)
open VerificationSelectorJoint (pack view action)
open VerificationSelectorExit (value)
open Foundations.VerificationSelectorReduction

theorem solution (p : MAC.Params) (L i : ℕ) (A : Machine 2) :
    let d := VerificationSelectorDriver.machine p A
    let s := (VerificationSelectorState.enc (.live i,[])).length
    (reduction p L i A).cost ≤ fixFactor 0*(InlineFwd.fwdFactor0 (VerificationSelectorFamily.family p d.time L i A.time)
      (VerificationSelectorFamily.clock p d.time L i A.time) (VerificationSelectorFamily.outLen L A.time) s*
        InlineFwd.wsFactor s*(4*(A.time+(MAC.paramsWord p).length+A.cost+39)^7)) := by
  exact Foundations.VerificationSelectorReduction.budget p L i A
