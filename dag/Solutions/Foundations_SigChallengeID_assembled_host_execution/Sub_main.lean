import Definitions.Def_Foundations_SigChallengeIDHostRun

open Foundations
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostFamily (family machine)
open SigChallengeIDHostDriver (driver ports)
open SigChallengeIDHostRun

theorem solution {S U : Type} (weak : Bool) (pw aw : W) (n L B R V N cap : ℕ) (A : Machine 5)
    (O : Fin 2 × W → StateT U PMF W) (enc : S → W) (inv : ℕ → S → Prop)
    (mono : ∀ j s,inv (j+1) s → inv j s) (setup : W → S × U → PMF (S × U))
    (input : S × U → W) (session : Fin 5 × W → StateT (S × U) PMF W) (finish : W → StateT (S × U) PMF W)
    (x : W) (s : S) (u : U) (hx : x.length≤V)
    (hs : inv (driver A R V N).time s) (he : enc s=[])
    (hin : ∀ t∈(setup x (s,u)).support,(input t).length≤R)
    (hout : ∀ w t,∀ r∈(finish w t).support,r.1.length≤N)
    (physical : ∀ j i b st,b.length≤(driver A R V N).time → inv (j+1) st →
      Relay.FwdRuns O (family weak pw aw n L B i) (Inline.layout b [] (enc st))
        (fun t => ((ports setup input session finish) (i,b) (st,t)).map fun r => (Inline.layout b r.1 (enc r.2.1),r.2.2)))
    (fits : ∀ j i b st t,b.length≤(driver A R V N).time → inv (j+1) st →
      ∀ r∈((ports setup input session finish) (i,b) (st,t)).support,inv j r.2.1 ∧ r.1.length≤cap) :
    (machine weak pw aw n L B R V N cap A).runWith O x u =
      ((setup x (s,u)).bind fun t => (A.runWith session (input t) t).bind fun r => finish r.1 r.2).map
        (fun r => (r.1,r.2.2)) := by
  exact SigChallengeIDHostRun.run weak pw aw n L B R V N cap A O enc inv mono setup input session finish x s u hx hs he hin hout physical fits
