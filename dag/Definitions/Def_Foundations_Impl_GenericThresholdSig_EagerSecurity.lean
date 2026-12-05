import Definitions.Def_Foundations_Impl_GenericThresholdSig_SecurityBound
import Definitions.Def_Foundations_CramerShoup_Kit

/-! # Moving independent server keys before the adaptive setup query

The static corruption set may depend on the adversary's coins and prior
malformed requests. Drawing the keys first preserves the joint law of the
forgery, signing history and accepted corruption set.
-/
namespace Foundations.GenericThresholdSig.SecurityTrace
open SigabaNeo Cslib

open Classical in
noncomputable def request (p : ThresholdSig.Params) (q : Fin 2 × Word) (s : St) : Option (Finset ℕ) :=
  if q.1=ThresholdSig.setupOp ∧ s.1.keys=none then
    (match Threshold.decodeSet q.2 with
     | some L => if Threshold.IsIndexSet p.n (p.t-1) L then some L else none
     | none => none) else none

noncomputable def installed (p : ThresholdSig.Params) (K : Keys) (L : Finset ℕ) (s : St) : Word × St :=
  (encodeTuple [K.1,K.2.1,encodeTuple (Threshold.sharesAt p.n K.2.2 L)],
    {s.1 with keys:=some K},L)

noncomputable def eager (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (K : Keys)
    (q : Fin 2 × Word) (s : St) : PMF (Word × St) :=
  match request p q s with
  | some L => PMF.pure (installed p K L s)
  | none => oracle p I q s

theorem request_ok {p : ThresholdSig.Params} {q : Fin 2 × Word} {s : St} {L : Finset ℕ}
    (h : request p q s=some L) :
    q.1=ThresholdSig.setupOp ∧ s.1.keys=none ∧ Threshold.decodeSet q.2=some L ∧ Threshold.IsIndexSet p.n (p.t-1) L := by
  classical
  unfold request at h
  split at h
  · next hp =>
      cases hl : Threshold.decodeSet q.2 with
      | none => simp [hl] at h
      | some L' =>
        by_cases hL : Threshold.IsIndexSet p.n (p.t-1) L'
        · simp [hl,hL] at h; subst L'; exact ⟨hp.1,hp.2,rfl,hL⟩
        · simp [hl,hL] at h
  · simp at h

theorem setup_draw (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (q : Fin 2 × Word) (s : St)
    (L : Finset ℕ) (h : request p q s = some L) :
    oracle p I q s = (ThresholdSig.keyGen p I).map (fun K => installed p K L s) := by
  classical
  obtain ⟨hop,hk,hl,hv⟩ := request_ok h
  simp [oracle,ThresholdSig.thOracle,record,hop,hk,hl,hv,PMF.map_comp,Function.comp_def,installed]

theorem keys_unchanged (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (q : Fin 2 × Word)
    (s : St) (hn : request p q s=none) (r : Word × St) (hr : r ∈ (oracle p I q s).support) :
    r.2.1.keys=s.1.keys := by
  classical
  obtain ⟨⟨v,t⟩,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  unfold ThresholdSig.thOracle at ht
  by_cases hop : q.1=ThresholdSig.setupOp
  · simp only [hop,ite_true] at ht
    cases hk : s.1.keys with
    | some K => simp [hk] at ht; obtain ⟨_,rfl⟩ := ht; exact hk
    | none =>
      cases hl : Threshold.decodeSet q.2 with
      | none => simp [hk,hl] at ht; obtain ⟨_,rfl⟩ := ht; exact hk
      | some L =>
        have hv : ¬Threshold.IsIndexSet p.n (p.t-1) L := by intro h; simp [request,hop,hk,hl,h] at hn
        simp [hk,hl,hv] at ht; obtain ⟨_,rfl⟩ := ht; exact hk
  · simp only [hop,ite_false] at ht
    cases hk : s.1.keys with
    | none => simp [hk] at ht; obtain ⟨_,rfl⟩ := ht; exact hk
    | some K =>
      by_cases hm : ThresholdSig.IsMsg p q.2
      · simp only [hk,hm,ite_true,PMF.mem_support_map_iff] at ht
        obtain ⟨_,_,e⟩ := ht; cases e; rfl
      · simp [hk,hm] at ht; obtain ⟨_,rfl⟩ := ht; exact hk

theorem eager_run (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (A : Machine 2) :
    run p I A = (ThresholdSig.keyGen p I).bind (fun K =>
      A.runWith (eager p I K) (ThresholdSig.paramsWord p) (({}:ThresholdSig.GameState),∅)) := by
  let O := oracle p I
  let H := eager p I
  let μ := ThresholdSig.keyGen p I
  let pre := fun s : St => s.1.keys=none
  let rel := fun K (s : St) => s.1.keys=some K
  refine CSKit.runWith_factor_rel μ O H pre rel ?_ ?_ (A.machine.runOracle A.time (ThresholdSig.paramsWord p)) _ rfl
  · intro K _ s hs q
    have hn : request p q s=none := by
      unfold request; simp [show s.1.keys=some K from hs]
    exact ⟨by simp [O,H,eager,hn],fun r hr => (keys_unchanged p I q s hn r hr).trans hs⟩
  · intro s hs q
    cases h : request p q s with
    | none => exact Or.inl ⟨fun _ _ => by simp [H,eager,h,O],fun r hr => (keys_unchanged p I q s h r hr).trans hs⟩
    | some L =>
      refine Or.inr ⟨?_,?_⟩
      · rw [show O q s = _ from setup_draw p I q s L h, ← PMF.bind_pure_comp];simp [μ,H,eager,h,Function.comp_def]
      · intro K _ r hr
        have he : r = installed p K L s := by simpa [H,eager,h] using hr
        rw [he];rfl

noncomputable def eagerExperiment (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (A : Machine 2) (K : Keys) :=
  (A.runWith (eager p I K) (ThresholdSig.paramsWord p) (({}:ThresholdSig.GameState),∅)).bind (fun r =>
    (finish p I (r.1,r.2.1)).map (fun o => (o,r.2)))

theorem iid_experiment (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (B : ℕ) (h : Laws p b S I B) (A : Machine 2) :
    experiment p I A = (iid (Signature.keyGen b S) p.n).bind (fun ks => eagerExperiment p I A (pack ks)) := by
  rw [experiment,eager_run,h.gen,PMF.bind_map,PMF.bind_bind]
  rfl

end Foundations.GenericThresholdSig.SecurityTrace
