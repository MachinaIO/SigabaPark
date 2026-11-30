import Definitions.Def_Foundations_SigChallengeIDCappedSessions

open Foundations SigabaNeo Cslib SigChallengeIDControlPorts SigChallengeIDSession SigChallengeIDCappedSessions

theorem Foundations.SigChallengeID.capped_session_equivalence
    (atk : ID.Attack) (n : ℕ) (sig : W → PMF W) (dec : W → W → PMF W)
    (A : Machine atk.channels.length) (input : W) :
    simulate atk n sig dec A input=A.runWith (SigChallengeIDCappedSessions.oracle atk n A.time sig dec) input {} := by
  sorry
