import Definitions.Def_Foundations_SigChallengeIDHostCertificate
import Definitions.Def_Foundations_SigChallengeIDHostFuel

/-! # Assembled driver with step-indexed private storage
A handler may grow its serialized state by one operation. Its preservation
obligation consumes one step of the actual driver clock.
-/
namespace Foundations.SigChallengeIDHostRun
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostFamily (family machine)
open SigChallengeIDHostDriver (driver ports)

theorem run {S U : Type} (weak : Bool) (pw aw : W) (n L B R V N cap : ℕ) (A : Machine 5)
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
  let H := family weak pw aw n L B
  unfold machine SigChallengeIDNativeHost.host
  rw [InlineFwd.runWith_fwdMachine_fuel H _ [] _ cap O enc inv mono (ports setup input session finish)
    (fun i => Finset.single_le_sum (fun k _ => Nat.zero_le ((H k).time)) (Finset.mem_univ i))
    physical fits s hs he x u,SigChallengeIDHostDriver.law _ _ _ _ _ _ _ _ _ _ hx hin hout]

end Foundations.SigChallengeIDHostRun
