import Definitions.Def_Foundations_VerificationSelectorDriver

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib VerificationReplay VerificationCapture VerificationCaptureGame
open VerificationSelector (selectQuery)
open Foundations.VerificationSelectorDriver

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (k : W) (i : ℕ) (A : Machine 2) :
    ((machine p A).runWith (ports p I k i A.time) [] ([],[])).map (fun z => (z.1,z.2.2)) =
      ProbOracleComp.runWith (MAC.signOracle p I k)
        (selectQuery p (A.machine.runOracle A.time (MAC.paramsWord p)) [] i) [] := by
  exact Foundations.VerificationSelectorDriver.law p I k i A
