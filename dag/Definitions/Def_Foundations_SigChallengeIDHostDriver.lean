import Definitions.Def_Foundations_SigChallengeIDSigningHistory
import Definitions.Def_Foundations_ThresholdOracleDriver
import Definitions.Def_Foundations_QFetchU

/-! # Adaptive five-channel host with input installation and terminal extraction

The native driver accepts the underlying primitive experiment's public input.
It installs this input once, fetches the ID-facing input, and runs the original
adversary on the five session channels. A final query obtains the forgery
even when the adversary exhausts its own clock. The setup and extraction
routines are separate from the five protocol operations.
-/
namespace Foundations.SigChallengeIDHostDriver
open SigabaNeo Cslib
abbrev W := List Bool
variable {S : Type} {ops : ℕ}

noncomputable def driver (A : Machine ops) (readLimit baseLimit outputLimit : ℕ) :=
  ThresholdOracleDriver.driver (QFetchU.machine [] readLimit A) [] baseLimit outputLimit

noncomputable def ports (setup : W → S → PMF S) (input : S → W)
    (step : Fin ops × W → StateT S PMF W) (finish : W → StateT S PMF W) :=
  ThresholdOracleDriver.oracle setup
    (fun (o,w) => Fin.lastCases (fun s => PMF.pure (input s,s)) (fun j => step (j,w)) o) finish

theorem law (A : Machine ops) (readLimit baseLimit outputLimit : ℕ)
    (setup : W → S → PMF S) (input : S → W) (step : Fin ops × W → StateT S PMF W)
    (finish : W → StateT S PMF W) (x : W) (s : S) (hx : x.length≤baseLimit)
    (hin : ∀ t ∈ (setup x s).support,(input t).length≤readLimit)
    (ho : ∀ w t, ∀ a ∈ (finish w t).support,a.1.length≤outputLimit) :
    (driver A readLimit baseLimit outputLimit).runWith (ports setup input step finish) x s =
      (setup x s).bind fun t => (A.runWith step (input t) t).bind (fun r => finish r.1 r.2) := by
  unfold driver ports
  rw [ThresholdOracleDriver.law _ _ _ _ _ _ _ ho _ hx]
  apply Probability.PMF.bind_congr_on_support
  intro t ht
  let O : Fin (ops+1) × W → StateT S PMF W :=
    fun (o,w) => Fin.lastCases (fun t => PMF.pure (input t,t)) (fun j => step (j,w)) o
  have fetch : O (Fin.last ops,[]) t=PMF.pure (input t,t) := by simp [O]
  have rest : (fun q : Fin ops × W => O (q.1.castSucc,q.2))=step := by funext q; simp [O]
  have bound : ∀ r ∈ (O (Fin.last ops,[]) t).support,r.1.length≤readLimit := by
    rw [fetch];intro r hr;rw [PMF.mem_support_pure_iff] at hr;simpa [hr] using hin t ht
  change (((QFetchU.machine [] readLimit A).runWith O [] t).bind _) = _
  rw [QFetchU.machine_law,fetch,PMF.pure_bind,rest]
  exact bound

theorem cost (A : Machine ops) (readLimit baseLimit outputLimit : ℕ) :
    (driver A readLimit baseLimit outputLimit).cost ≤
      4*(baseLimit+outputLimit+QFetchU.factor ops 0 readLimit*A.cost+39)^7 := by
  refine (ThresholdOracleDriver.cost_uniform _ _ _ _).trans ?_
  simp only [List.length_nil,Nat.add_zero]
  have h := QFetchU.machine_cost ([] : W) readLimit A
  gcongr
  exact h

end Foundations.SigChallengeIDHostDriver
