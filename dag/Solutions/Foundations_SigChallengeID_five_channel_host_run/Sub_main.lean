import Definitions.Def_Foundations_SigChallengeIDNativeHost

open Foundations SigabaNeo Cslib SigChallengeIDHostDriver SigChallengeIDNativeHost InlineFwd Relay

theorem solution
    {hostOps m : ℕ} {S U : Type}
    (A : Machine 5) (R V N : ℕ) (H : Fin (5+1+2) → FwdRoutine (m+3) hostOps)
    (ws : W) (L : ℕ) (base : Fin hostOps × W → StateT U PMF W)
    (enc : S → W) (inv : S → Prop) (setup : W → S × U → PMF (S × U)) (input : S × U → W)
    (session : Fin 5 × W → StateT (S × U) PMF W) (finish : W → StateT (S × U) PMF W)
    (x : W) (s : S) (u : U) (hx : x.length≤V) (hs : inv s) (he : enc s=ws)
    (hin : ∀ t ∈ (setup x (s,u)).support,(input t).length≤R)
    (ho : ∀ w t, ∀ a ∈ (finish w t).support,a.1.length≤N)
    (physical : ∀ i b st, b.length≤(driver A R V N).time → inv st →
      FwdRuns base (H i) (Inline.layout b [] (enc st)) (fun t =>
        ((ports setup input session finish) (i,b) (st,t)).map fun r => (Inline.layout b r.1 (enc r.2.1),r.2.2)))
    (fits : ∀ i b st t, b.length≤(driver A R V N).time → inv st →
      ∀ r ∈ ((ports setup input session finish) (i,b) (st,t)).support,inv r.2.1 ∧ r.1.length≤L) :
    (host A R V N H ws L).runWith base x u =
      ((setup x (s,u)).bind fun t => (A.runWith session (input t) t).bind fun r => finish r.1 r.2).map
        (fun r => (r.1,r.2.2)) := by
  exact SigChallengeIDNativeHost.run A R V N H ws L base enc inv setup input session finish x s u hx hs he hin ho physical fits
