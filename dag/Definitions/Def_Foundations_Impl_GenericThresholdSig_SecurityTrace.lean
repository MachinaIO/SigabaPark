import Definitions.Def_Foundations_Impl_GenericThresholdSig_Machine
import Definitions.Def_Foundations_InlineRelay

/-! # Recording the static corruption set in threshold signature Attack Game 22.1

The original challenger retains its signing-query log but discards the accepted
corruption set. This extension records that set privately. Projection preserves
the entire experiment for arbitrary adaptive oracle machines.
-/
namespace Foundations.GenericThresholdSig.SecurityTrace
open SigabaNeo Cslib
abbrev St := ThresholdSig.GameState × Finset ℕ
abbrev Keys := Word × Word × Word

open Classical in
noncomputable def record (p : ThresholdSig.Params) (q : Fin 2 × Word) (s : St) : Finset ℕ :=
  if q.1 = ThresholdSig.setupOp ∧ s.1.keys = none then
    match Threshold.decodeSet q.2 with
    | some L => if Threshold.IsIndexSet p.n (p.t-1) L then L else s.2
    | none => s.2
  else s.2

noncomputable def oracle (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (q : Fin 2 × Word)
    (s : St) : PMF (Word × St) :=
  (ThresholdSig.thOracle p I q s.1).map (fun r => (r.1,r.2,record p q s))

noncomputable def run (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (A : Machine 2) :=
  A.runWith (oracle p I) (ThresholdSig.paramsWord p) (({} : ThresholdSig.GameState),∅)

theorem projection (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (A : Machine 2) :
    A.runWith (ThresholdSig.thOracle p I) (ThresholdSig.paramsWord p) {} =
    (run p I A).map (fun r => (r.1,r.2.1)) := by
  refine Relay.runWith_stateMap (oracle p I) (ThresholdSig.thOracle p I) Prod.fst ?_ (A.machine.runOracle A.time (ThresholdSig.paramsWord p)) (({} : ThresholdSig.GameState),∅)
  intro q s
  simp [oracle,PMF.map_comp,Function.comp_def]; exact (PMF.map_id _).symm

def reachable (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (s : St) : Prop :=
  ∀ K, s.1.keys = some K → K ∈ (ThresholdSig.keyGen p I).support ∧ Threshold.IsIndexSet p.n (p.t-1) s.2

theorem reachable_step (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (q : Fin 2 × Word)
    (s : St) (hs : reachable p I s) (a : Word) (t : St) (ht : (a,t) ∈ (oracle p I q s).support) :
    reachable p I t := by
  classical
  obtain ⟨⟨ans,st⟩,h,eq⟩ := (PMF.mem_support_map_iff ..).mp ht
  cases eq
  unfold ThresholdSig.thOracle at h
  by_cases hop : q.1 = ThresholdSig.setupOp
  · simp only [hop,if_true] at h
    cases hk : s.1.keys with
    | some K =>
      simp [hk] at h
      obtain ⟨_,rfl⟩ := h
      simpa [record,hop,hk] using hs
    | none =>
      cases hl : Threshold.decodeSet q.2 with
      | none =>
        simp [hk,hl] at h; obtain ⟨_,rfl⟩ := h
        exact fun _ he => by simp [hk] at he
      | some L =>
        by_cases hv : Threshold.IsIndexSet p.n (p.t-1) L
        · simp only [hk,hl,hv,if_true,PMF.mem_support_map_iff] at h
          obtain ⟨K,hK,e⟩ := h
          cases e
          intro K' he
          obtain rfl : K = K' := Option.some.inj he
          exact ⟨hK,by simpa [record,hop,hk,hl,hv] using hv⟩
        · simp [hk,hl,hv] at h; obtain ⟨_,rfl⟩ := h
          exact fun _ he => by simp [hk] at he
  · simp only [hop,if_false] at h
    cases hk : s.1.keys with
    | none =>
      simp [hk] at h; obtain ⟨_,rfl⟩ := h
      exact fun _ he => by simp [hk] at he
    | some K =>
      by_cases hm : ThresholdSig.IsMsg p q.2
      · simp only [hk,hm,if_true,PMF.mem_support_map_iff] at h
        obtain ⟨_,_,e⟩ := h; cases e
        intro K' he
        exact ⟨(hs K' (hk.trans he)).1,by simpa [record,hop] using (hs K' (hk.trans he)).2⟩
      · simp [hk,hm] at h; obtain ⟨_,rfl⟩ := h
        simpa [record,hop] using hs

theorem reachable_run (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (A : Machine 2)
    (r : Word × St) (hr : r ∈ (run p I A).support) : reachable p I r.2 := by
  exact ProbOracleComp.runWith_invariant (oracle p I) (reachable p I) (reachable_step p I)
    (A.machine.runOracle A.time (ThresholdSig.paramsWord p)) _ (fun K hk => by cases hk) r.1 r.2 hr

noncomputable def finish (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (r : Word × ThresholdSig.GameState) :
    PMF ThresholdSig.Outcome :=
  match r.2.keys, decodeArgs 2 r.1 with
  | some K, some [m,w] => (ThresholdSig.verify p I K.1 m w).map (fun v => (some (m,w),r.2.queried,v))
  | _,_ => PMF.pure (none,r.2.queried,[])

noncomputable def experiment (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (A : Machine 2) :
    PMF (ThresholdSig.Outcome × St) :=
  (run p I A).bind (fun r => (finish p I (r.1,r.2.1)).map (fun o => (o,r.2)))

theorem marginal (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (A : Machine 2) :
    ThresholdSig.forgeExp p I A = (experiment p I A).map Prod.fst := by
  unfold ThresholdSig.forgeExp
  rw [projection,PMF.bind_map,experiment,PMF.map_bind]
  congr 1; funext r
  simp [PMF.map_comp,Function.comp_def,finish]; exact (PMF.map_id _).symm

end Foundations.GenericThresholdSig.SecurityTrace
