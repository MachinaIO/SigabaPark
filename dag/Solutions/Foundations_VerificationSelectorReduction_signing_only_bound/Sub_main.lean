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

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (A : Machine 2) :
    MAC.vqExp p I A true≤∑ i∈Finset.range A.time,
      MAC.forgeExp p I (reduction p (I.machine MAC.Alg.sign).time i A) true := by
  exact Foundations.VerificationSelectorReduction.bound p I A
