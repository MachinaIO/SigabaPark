import Definitions.Def_Foundations_SigChallengeIDSessionClock

open Foundations SigabaNeo Cslib SigChallengeIDControlPorts SigChallengeIDSession SigChallengeIDVerifierOpenPort

theorem solution
    (atk : ID.Attack) (n : ℕ) (sign : W → PMF W) (dec : W → W → PMF W)
    (A : Machine atk.channels.length) (input vk saved : W) :
    ∀ r ∈ (simulate atk n sign dec A input).support,
      (packet vk saved r.2).length≤2*(vk.length+saved.length)+2*A.time*(2*n+5)+8 := by
  exact SigChallengeIDSessionClock.storage atk n sign dec A input vk saved
