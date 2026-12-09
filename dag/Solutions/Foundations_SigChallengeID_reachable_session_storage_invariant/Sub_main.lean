import Definitions.Def_Foundations_SigChallengeIDSessionInvariant

open Foundations SigabaNeo Cslib SigChallengeIDControlPorts SigChallengeIDSession SigChallengeIDSessionInvariant

theorem solution
    (atk : ID.Attack) (n : ℕ) (sign : W → PMF W) (dec : W → W → PMF W)
    (A : Machine atk.channels.length) (input : W) :
    ∀ r ∈ (simulate atk n sign dec A input).support,valid n r.2 := by
  exact SigChallengeIDSessionInvariant.reachable atk n sign dec A input
