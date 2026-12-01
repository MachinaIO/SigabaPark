import Definitions.Def_Foundations_OAEPRelayExposure
namespace Foundations.OAEPRelayExposure
open SigabaNeo Cslib ROM OAEPJournalInterpreter OAEPChallengeReadHit OAEPJournalExposure
open scoped ENNReal
theorem _root_.solution {α : Type} (plus : Bool) (p : Params) (h z Q : ℕ) (m : Word)
    (s : ROM.State) (next : Word → Script α) (cap : h≤p.outLen) (hq : Budget plus p h z Q s next) :
    OAEPRetainedChallenge.risk plus p h z s next (keys plus m) ≤
      publicJoint plus p h z m s next + Q*(1/2^h:ℝ≥0∞) := by
  exact OAEPRelayExposure.public_risk plus p h z Q m s next cap hq
end Foundations.OAEPRelayExposure
