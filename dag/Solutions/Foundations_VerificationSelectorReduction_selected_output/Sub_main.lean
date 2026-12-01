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

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (k : W) (i : ℕ) (A : Machine 2) (x : W) :
    (reduction p (I.machine MAC.Alg.sign).time i A).runWith (MAC.signOracle p I k) x []=
      ProbOracleComp.runWith (MAC.signOracle p I k)
        (VerificationSelector.selectQuery p (A.machine.runOracle A.time (MAC.paramsWord p)) [] i) [] := by
  exact Foundations.VerificationSelectorReduction.output p I k i A x
