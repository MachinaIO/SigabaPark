import Definitions.Def_Foundations_VerificationCaptureGame

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib VerificationReplay VerificationCapture
open VerificationSelector (selectQuery fresh)
open Foundations.VerificationCaptureGame

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (A : Machine 2) :
    MAC.vqExp p I A true ≤ ∑ i ∈ Finset.range A.time,
      ((uniformWord p.keyLen).bind fun k =>
        ((A.runWith (oracle p I k) (MAC.paramsWord p) (wire (.live i),[])).map result).bind fun z =>
          MAC.forgeryWins p I k z.2 z.1) true := by
  exact Foundations.VerificationCaptureGame.bound p I A
