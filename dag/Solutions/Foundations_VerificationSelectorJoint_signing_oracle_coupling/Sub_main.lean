import Definitions.Def_Foundations_VerificationSelectorJoint

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib
open VerificationReplay (W Signed)
open VerificationCapture (Cursor wire)
open VerificationSelectorFamily (host)
open VerificationSelectorState (State signNext verifyNext)
open VerificationSigningGate (mark allowed)
open VerificationSigningPacket (dest reply dummy)
open VerificationSelectorExit (value)
open Foundations.VerificationSelectorJoint

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (k : W) (R : ℕ) (q : Fin 4 × W) (s : State) :
    host (MAC.signOracle p I k) p R q (pack s)=((ports p I k R) q s).map (fun z => (z.1,pack z.2)) := by
  exact Foundations.VerificationSelectorJoint.coupled p I k R q s
