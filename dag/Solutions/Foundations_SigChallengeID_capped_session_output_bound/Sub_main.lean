import Definitions.Def_Foundations_SigChallengeIDCappedSessions

open Foundations SigabaNeo Cslib SigChallengeIDControlPorts SigChallengeIDCappedSessions

theorem solution
    (atk : ID.Attack) (n T Z : ℕ) (sig : W → PMF W) (dec : W → W → PMF W)
    (hs : ∀ c,∀ z ∈ (sig c).support,z.length≤Z) (q : Fin atk.channels.length × W) (s : ID.GameState)
    (h : Inv n T s) :
    ∀ r ∈ (SigChallengeIDCappedSessions.oracle atk n T sig dec q s).support,r.1.length≤2*T+2*n+Z+2 := by
  exact SigChallengeIDCappedSessions.outputs atk n T Z sig dec hs q s h
