import Definitions.Def_Foundations_SigChallengeIDHostDriver
import Definitions.Def_Foundations_InlineForward

/-! # Native host assembly for the five-channel identification reductions

The host installs forwarding routines for setup, ID input, terminal output
and all five adaptive session operations. Its public input is supplied by
the base authentication game. The run law uses the per-port realization
and state invariant, and the cost charges the actual routines and clock.
-/
namespace Foundations.SigChallengeIDNativeHost
open SigabaNeo Cslib SigChallengeIDHostDriver InlineFwd Relay
variable {ops hostOps m : ℕ} {S U : Type}

noncomputable def host (A : Machine ops) (R V N : ℕ)
    (H : Fin (ops+1+2) → FwdRoutine (m+3) hostOps) (ws : W) (L : ℕ) : Machine hostOps :=
  fwdMachine H (driver A R V N) ws (∑ i,(H i).time) L

theorem costed (A : Machine ops) (R V N : ℕ) (H : Fin (ops+1+2) → FwdRoutine (m+3) hostOps)
    (ws : W) (L : ℕ) :
    (host A R V N H ws L).cost ≤ (fwdFactor0 H (∑ i,(H i).time) L ws.length * wsFactor ws.length) *
      (4*(V+N+QFetchU.factor ops 0 R*A.cost+39)^7) := by
  exact (cost_fwdMachine_le ..).trans (Nat.mul_le_mul_left _ (SigChallengeIDHostDriver.cost ..))

theorem run (A : Machine ops) (R V N : ℕ) (H : Fin (ops+1+2) → FwdRoutine (m+3) hostOps)
    (ws : W) (L : ℕ) (base : Fin hostOps × W → StateT U PMF W)
    (enc : S → W) (inv : S → Prop) (setup : W → S × U → PMF (S × U)) (input : S × U → W)
    (session : Fin ops × W → StateT (S × U) PMF W) (finish : W → StateT (S × U) PMF W)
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
  unfold host
  rw [runWith_fwdMachine H (driver A R V N) ws _ L base enc inv (ports setup input session finish)
    (fun i => Finset.single_le_sum (fun j _ => Nat.zero_le ((H j).time)) (Finset.mem_univ i))
    physical fits s hs he x u,SigChallengeIDHostDriver.law _ _ _ _ _ _ _ _ _ _ hx hin ho]

end Foundations.SigChallengeIDNativeHost
