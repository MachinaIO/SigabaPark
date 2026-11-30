import Definitions.Def_Foundations_SigChallengeIDNativeHost

open Foundations SigabaNeo Cslib SigChallengeIDHostDriver SigChallengeIDNativeHost InlineFwd Relay

theorem solution
    {hostOps m : ℕ}
    (A : Machine 5) (R V N : ℕ) (H : Fin (5+1+2) → FwdRoutine (m+3) hostOps)
    (ws : W) (L : ℕ) :
    (host A R V N H ws L).cost ≤ (fwdFactor0 H (∑ i,(H i).time) L ws.length * wsFactor ws.length) *
      (4*(V+N+QFetchU.factor 5 0 R*A.cost+39)^7) := by
  exact SigChallengeIDNativeHost.costed A R V N H ws L
