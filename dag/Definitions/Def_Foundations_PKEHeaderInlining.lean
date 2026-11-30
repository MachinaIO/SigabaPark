import Definitions.Def_Foundations_PKEHeaderInvariant

/-! The ordinary CCA adversary obtained by inlining the four driver handlers.
Its equality with the target experiment requires only the individual routine
execution laws, at the stated bounded private stores. -/
namespace Foundations.PKE.HeaderDriver
open SigabaNeo Cslib AuthenticatedHeader HeaderRelay HeaderReplay Relay

def stateWord (s : Word × Log) := encodeTuple [false :: pairLog s.2,cipherLog s.2,s.1]

noncomputable def base (p src : Params) (I : Impl sig) (A : Machine 2) :=
  driver (HybridRelay.viewCap src I) (HybridRelay.viewCap p I) A

noncomputable def adversary {m : ℕ} (p src : Params) (I : Impl sig) (A : Machine 2)
    (H : Fin 4 → FwdRoutine (m+3) 2) (Q : ℕ) :=
  InlineFwd.fwdMachine H (base p src I A) (stateWord ([],[])) Q
    (replyCap p (base p src I A).time (cost I+1))

theorem experiment_of_runs {m : ℕ} (p src : Params) (I : Impl sig) (D : ℕ) (single b : Bool) (A : Machine 2)
    (hdom : Domain p src D) (hc : Correct src I) (H : Fin 4 → FwdRoutine (m+3) 2) (Q : ℕ)
    (hQ : ∀ o,(H o).time≤Q)
    (runs : ∀ k∈(keyGen src I).support, ∀ o w s, w.length≤(base p src I A).time →
      invariant D A.time (cost I+1) (base p src I A).time s →
      FwdRuns (ccaOracle src I single b k.1 k.2) (H o) (Inline.layout w [] (stateWord s))
        (fun t => (joint p D A.time single (ccaOracle src I single b k.1 k.2) (o,w) (s,t)).map fun r =>
          (Inline.layout w r.1 (stateWord r.2.1),r.2.2))) :
    outputsOne (ccaExp src I single b (adversary p src I A H Q)) =
    outputsOne (HeaderExperiment.game p src I D single b A) := by
  rw [←acceptance p src I D single b A hdom hc]
  have eq : ccaExp src I single b (adversary p src I A H Q) =
      (execution p src I D single b A).map fun r => (r.1,r.2.2) := by
    simp only [ccaExp,execution,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro k hk
    apply InlineFwd.runWith_fwdMachine H (base p src I A) _ _ _ _ stateWord
      (invariant D A.time (cost I+1) (base p src I A).time) _ hQ (runs k hk)
    · intro o w s t hw hs
      exact step_bound p D A.time (cost I+1) _ single _ (host_length src I single b k.1 k.2) o w hw s hs t
    · simp [invariant,bounded]
    · rfl
  simp [eq,outputsOne,prob,PMF.toOuterMeasure_map_apply,Set.preimage_ofPred_eq]

end Foundations.PKE.HeaderDriver
