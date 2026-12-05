import Definitions.Def_Foundations_PKEHeaderCapped

/-! Equality between the authenticated-header experiment and the driver on the
source public-key view under a bounded forwarding oracle. The physical driver
uses the same code and clock in both challenge worlds. -/
namespace Foundations.PKE.HeaderDriver
open SigabaNeo Cslib HeaderRelay AuthenticatedHeader

def attach {S : Type} (pk : Word) (s : Log × S) := ((pk,s.1),s.2)

noncomputable def joint {S : Type} (p : Params) (D T : ℕ) (single : Bool)
    (O : Fin 2 × Word → StateT S PMF Word) :
    Fin 4 × Word → StateT ((Word × Log) × S) PMF Word :=
  dispatch (fun x s => ((HybridRelay.readKey x,[]),s.2)) (fun s => view p s.1.1)
    (fun q s => (capped p D T O single q (s.1.2,s.2)).map fun r => (r.1,attach s.1.1 r.2))

theorem concrete (p src : Params) (I : Impl sig) (D : ℕ) (single : Bool)
    (A : Machine 2) {S : Type} (O : Fin 2 × Word → StateT S PMF Word) (s : S)
    (k : Word × Word) (hk : k∈(keyGen src I).support) :
    (driver (HybridRelay.viewCap src I) (HybridRelay.viewCap p I) A).runWith
        (joint p D A.time single O) (view src k.1) (([],[]),s) =
      (A.runWith (handler p D O single) (view p k.1) ([],s)).map fun r => (r.1,attach k.1 r.2) := by
  rw [joint,public_view p src I A _ _ _ _ k hk (by simp [HybridRelay.readKey_view]),← capped_run]
  simp only [HybridRelay.readKey_view]
  apply OneShot.runWith_relabel (capped p D A.time O single) _ (attach k.1) _ (A.machine.runOracle A.time (view p k.1)) ([],s)
  intro q t
  rfl

noncomputable def execution (p src : Params) (I : Impl sig) (D : ℕ) (single b : Bool) (A : Machine 2) :=
  (keyGen src I).bind fun k =>
    (driver (HybridRelay.viewCap src I) (HybridRelay.viewCap p I) A).runWith
      (joint p D A.time single (ccaOracle src I single b k.1 k.2)) (view src k.1) (([],[]),[])

theorem acceptance (p src : Params) (I : Impl sig) (D : ℕ) (single b : Bool) (A : Machine 2)
    (hd : Domain p src D) (hc : Correct src I) :
    outputsOne (execution p src I D single b A) = outputsOne (HeaderExperiment.game p src I D single b A) := by
  have eq : (execution p src I D single b A).map Prod.fst =
      (HeaderExperiment.relay p src I D single b A).map Prod.fst := by
    simp only [execution,HeaderExperiment.relay,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro k hk
    rw [concrete _ _ _ _ _ _ _ _ _ hk,PMF.map_comp]
    rfl
  have h := congrArg (fun μ => prob μ (·=[true])) eq
  rw [HeaderExperiment.full p src I D hd hc] at h
  simpa only [outputsOne,prob,PMF.toOuterMeasure_map_apply,Set.preimage_ofPred_eq] using h

end Foundations.PKE.HeaderDriver
