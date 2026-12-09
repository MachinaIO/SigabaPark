import Definitions.Def_Foundations_ThresholdAdaptiveForward
import Definitions.Def_Foundations_QFetchU
import Definitions.Def_Foundations_InputSubmit
import Definitions.Def_Foundations_HashSign_SCostKit

/-! Two-channel adaptive threshold CPA simulator. Port zero forwards the
original left/right request to the ordinary game. Three local randomized tape
programs handle auxiliary requests, fetch the public view, and initialize
private state from the ordinary key. The initial private tape is empty. -/
namespace Foundations.ThresholdAdaptiveMachine
open SigabaNeo SigabaNeo.Tape Prog Cslib Turing MRoutine
abbrev Word := List Bool
abbrev Programs := Fin 3 → XProg 42
abbrev Kernel := Word → Word → PMF (Word × Word)
abbrev layout := @Inline.layout 39

noncomputable def driver (A : Machine 2) (N V : ℕ) := InSubmit.submit (QFetchU.machine [] V A) N

noncomputable def port (p : XProg 42) (b : ℕ) (channels : ℕ := 1) :=
  fwdF (liftOps (ops' := channels) p.compile) (p.timeBoundT (fun _ => b))

theorem local_law {channels : ℕ} {τ : Type} (host : Fin channels × Word → StateT τ PMF Word)
    (p : XProg 42) (hp : p.WF) (b : ℕ) (w s : Word) (hw : w.length≤b) (hs : s.length≤b) :
    Relay.FwdRuns host (port p b channels) (layout w [] s)
      (fun t => (p.law (layout w [] s)).map fun v => (v,t)) := by
  have fit : Fits (layout w [] s) (fun _ => b) := by
    intro i; simp only [layout,Inline.layout]; split_ifs <;> simp_all
  have h := fwdRuns_of_sruns host _ _ ((srunsProg p hp (fun _ => b)).lift (ops':=channels)) _ fit
  simpa only [port,XProg.law,ProbOracleComp.runWith_sample] using h

noncomputable def family (P : Programs) (Q L B : ℕ) : Fin 4 → Relay.FwdRoutine 42 1 :=
  Fin.cases (ThresholdAdaptiveForward.routine 0 Q L B) (fun i => port (P i) (Q+B))

noncomputable def clock (P : Programs) (Q L B : ℕ) := ∑ i,(family P Q L B i).time

noncomputable def machine (A : Machine 2) (N V L B : ℕ) (P : Programs) : Machine 1 :=
  let D := driver A N V
  InlineFwd.fwdMachine (m := 39) (family P D.time L B) D [] (clock P D.time L B) L

noncomputable def oracle {τ : Type} (host : Fin 1 × Word → StateT τ PMF Word)
    (F : Fin 3 → Kernel) (L : ℕ) : Fin 4 × Word → StateT (Word × τ) PMF Word :=
  fun (o,w) (s,t) => Fin.cases
    ((host (0,w) t).map (fun r => (r.1.take L,(s,r.2))))
    (fun i => (F i w s).map (fun r => (r.1,(r.2,t)))) o

theorem simulated {τ : Type} (A : Machine 2) (N V L B : ℕ) (P : Programs) (F : Fin 3 → Kernel)
    (host : Fin 1 × Word → StateT τ PMF Word) (hp : ∀ i,(P i).WF)
    (localLaw : ∀ i w s, w.length≤(driver A N V).time → s.length≤B →
      (P i).law (layout w [] s) = (F i w s).map (fun r => layout w r.1 r.2))
    (bounded : ∀ i w s, w.length≤(driver A N V).time → s.length≤B →
      ∀ r∈(F i w s).support,r.1.length≤L ∧ r.2.length≤B) (x : Word) (t : τ) :
    (machine A N V L B P).runWith host x t =
      ((driver A N V).runWith (oracle host F L) x ([],t)).map (fun r => (r.1,r.2.2)) := by
  let Q := (driver A N V).time
  apply InlineFwd.runWith_fwdMachine (m:=39) _ _ _ _ _ host id (fun s : Word => s.length≤B)
    (oracle host F L) _ _ _ [] (by simp) rfl
  · exact fun o => Finset.single_le_sum (f := fun i => (family P Q L B i).time) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  · intro o w s hw hs
    induction o using Fin.cases with
    | zero =>
      simpa [family,oracle,PMF.map_comp,Function.comp_def] using ThresholdAdaptiveForward.runs host 0 Q L B w s hw hs
    | succ i =>
      have h := local_law host (P i) (hp i) (Q+B) w s (by change w.length≤Q at hw;omega) (by change s.length≤B at hs;omega)
      rw [localLaw i w s hw hs] at h
      simpa [family,oracle,PMF.map_comp,Function.comp_def,layout] using h
  · intro o w s t' hw hs r hr
    induction o using Fin.cases with
    | zero =>
      obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact ⟨hs,List.length_take_le ..⟩
    | succ i =>
      obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact (bounded i w s hw hs z hz).symm

theorem driver_law {σ : Type} (A : Machine 2) (N V : ℕ)
    (O : Fin 4 × Word → StateT σ PMF Word) (x : Word) (hx : x.length=N) (s : σ)
    (view : ∀ a ∈ (O (3,x) s).support, ∀ r ∈ (O (2,[]) a.2).support,r.1.length≤V) :
    (driver A N V).runWith O x s = (O (3,x) s).bind fun a => (O (2,[]) a.2).bind fun r =>
      A.runWith (fun q => O (q.1.castSucc.castSucc,q.2)) r.1 r.2 := by
  rw [driver,InSubmit.runWith_submit _ _ O x hx]
  apply Probability.PMF.bind_congr_on_support
  exact fun a ha => QFetchU.machine_law [] V (fun q => O (q.1.castSucc,q.2)) A a.2 (view a ha)

end Foundations.ThresholdAdaptiveMachine
