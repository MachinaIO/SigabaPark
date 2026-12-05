import Definitions.Def_Foundations_SigChallengeIDSessionClock

open Foundations SigabaNeo Cslib SigChallengeIDControlPorts SigChallengeIDSession SigChallengeIDVerifierOpenPort

theorem Foundations.SigChallengeID.clocked_packet_space
    (atk : ID.Attack) (n : ℕ) (sign : W → PMF W) (dec : W → W → PMF W)
    (A : Machine atk.channels.length) (input vk saved : W) :
    ∀ r ∈ (simulate atk n sign dec A input).support,
      (packet vk saved r.2).length≤2*(vk.length+saved.length)+2*A.time*(2*n+5)+8 := by
  sorry
