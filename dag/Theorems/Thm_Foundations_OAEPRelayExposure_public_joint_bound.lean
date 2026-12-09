import Definitions.Def_Foundations_OAEPRelayExposure
namespace Foundations.OAEPRelayExposure
open SigabaNeo Cslib ROM OAEPJournalInterpreter OAEPChallengeReadHit OAEPJournalExposure
open scoped ENNReal
theorem public_joint_bound {α : Type} (plus : Bool) (p : Params) (h z Q : ℕ) (m : Word)
    (s : ROM.State) (next : Word → Script α) (cap : h≤p.outLen) (hq : Budget plus p h z Q s next) :
    OAEPRetainedChallenge.risk plus p h z s next (keys plus m) ≤
      publicJoint plus p h z m s next + Q*(1/2^h:ℝ≥0∞) := by
  sorry
end Foundations.OAEPRelayExposure
