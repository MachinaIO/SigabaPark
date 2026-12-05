import Definitions.Def_Foundations_ThresholdDecAdaptiveRun

/-! # Sampling threshold decryption keys before adaptive setup -/
namespace Foundations.GenericThresholdDecC.KeyAverage
open SigabaNeo Cslib Threshold
open GenericThresholdSig (Word Key iid iid_support)
open Hybrid (St)
abbrev Keys := Word × Word × Word

open Classical in
noncomputable def request (p : ThresholdDec.Params) (q : Fin 3 × Word) (s : St) : Option (Finset ℕ) :=
  if q.1=ThresholdDec.setupOp ∧ s.1.keys=none then
    (decodeSet q.2).bind fun L => if IsIndexSet p.n (p.t-1) L then some L else none
  else none

noncomputable def install (p : ThresholdDec.Params) (K : Keys) (L : Finset ℕ) (s : St) : Word × St :=
  (encodeTuple [K.1,K.2.1,encodeTuple (sharesAt p.n K.2.2 L)],{s.1 with keys:=some K},L)

noncomputable def eager (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k r : ℕ) (bit : Bool) (K : Keys) (q : Fin 3 × Word) (s : St) :=
  match request p q s with
  | some L => PMF.pure (install p K L s)
  | none => Hybrid.oracle p b S E k r bit q s

theorem request_some (p : ThresholdDec.Params) (q : Fin 3 × Word) (s : St) (L : Finset ℕ)
    (h : request p q s=some L) :
    q.1=ThresholdDec.setupOp ∧ s.1.keys=none ∧ decodeSet q.2=some L ∧ IsIndexSet p.n (p.t-1) L := by
  classical
  unfold request at h
  split at h
  · next ok =>
      obtain ⟨z,hz,hh⟩ := Option.bind_eq_some_iff.mp h
      split at hh
      · cases hh; exact ⟨ok.1,ok.2,hz,by assumption⟩
      · cases hh
  · cases h

theorem draw (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k r : ℕ) (bit : Bool) (q : Fin 3 × Word) (s : St) (L : Finset ℕ)
    (h : request p q s=some L) :
    Hybrid.oracle p b S E k r bit q s =
      (ThresholdDec.keyGen p (implementation p b S E)).map (fun K => install p K L s) := by
  obtain ⟨hop,hk,hl,hv⟩ := request_some p q s L h
  have ne : ThresholdDec.setupOp ≠ ThresholdDec.encOp := by decide
  by_cases zero : r=0 <;> simp [Hybrid.oracle,Hybrid.real,ThresholdDec.ccaOracle,Hybrid.record,
    install,hop,hk,hl,hv,ne,zero,PMF.map_comp,Function.comp_def]

private theorem real_keep (p : ThresholdDec.Params) (I : Impl ThresholdDec.sig) (bit : Bool)
    (q : Fin 3 × Word) (s : St) (h : request p q s=none) (y : Word × St)
    (hy : y ∈ (Hybrid.real p I bit q s).support) : y.2.1.keys=s.1.keys := by
  obtain ⟨⟨a,t⟩,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  change t.keys=s.1.keys
  unfold ThresholdDec.ccaOracle at ht
  split at ht
  · next op =>
      split at ht
      · next L hk hl =>
          split at ht
          · next valid => simp [request,op,hk,hl,valid] at h
          · have e := (PMF.mem_support_pure_iff ..).mp ht; exact congrArg (fun x : Word × ThresholdDec.GameState => x.2.keys) e
      · have e := (PMF.mem_support_pure_iff ..).mp ht; exact congrArg (fun x : Word × ThresholdDec.GameState => x.2.keys) e
  · split at ht
    · split at ht
      · split at ht
        · obtain ⟨_,_,eq⟩ := (PMF.mem_support_map_iff ..).mp ht; cases eq; rfl
        · have e := (PMF.mem_support_pure_iff ..).mp ht; exact congrArg (fun x : Word × ThresholdDec.GameState => x.2.keys) e
      · have e := (PMF.mem_support_pure_iff ..).mp ht; exact congrArg (fun x : Word × ThresholdDec.GameState => x.2.keys) e
    · split at ht
      · split at ht
        · obtain ⟨_,_,eq⟩ := (PMF.mem_support_map_iff ..).mp ht; cases eq; rfl
        · have e := (PMF.mem_support_pure_iff ..).mp ht; exact congrArg (fun x : Word × ThresholdDec.GameState => x.2.keys) e
      · have e := (PMF.mem_support_pure_iff ..).mp ht; exact congrArg (fun x : Word × ThresholdDec.GameState => x.2.keys) e

theorem keep (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k r : ℕ) (bit : Bool) (q : Fin 3 × Word) (s : St)
    (h : request p q s=none) (y : Word × St)
    (hy : y ∈ (Hybrid.oracle p b S E k r bit q s).support) : y.2.1.keys=s.1.keys := by
  unfold Hybrid.oracle at hy
  split at hy
  · exact real_keep _ _ _ _ _ h y hy
  · split at hy
    · split at hy
      · split at hy
        · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy;rfl
        · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;rfl
      · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;rfl
    · exact real_keep _ _ _ _ _ h y hy

theorem averaged (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k r : ℕ) (bit : Bool) (A : Machine 3) :
    Hybrid.experiment p b S E k r bit A = (iid (PKE.keyGen b E) p.n).bind (fun ks =>
      A.runWith (eager p b S E k r bit (GenericThresholdDec.pack ks))
        (ThresholdDec.paramsWord p) (({} : ThresholdDec.GameState),∅)) := by
  let O := Hybrid.oracle p b S E k r bit
  let H := eager p b S E k r bit
  let μ := ThresholdDec.keyGen p (implementation p b S E)
  have eg : μ=(iid (PKE.keyGen b E) p.n).map GenericThresholdDec.pack := by
    unfold μ implementation
    rw [gen_eq,GenericThresholdDec.setup_law,base_gen]
  suffices hh : Hybrid.experiment p b S E k r bit A = μ.bind (fun K =>
      A.runWith (H K) (ThresholdDec.paramsWord p) (({} : ThresholdDec.GameState),∅)) by
    rw [hh,eg,PMF.bind_map]; rfl
  apply CSKit.runWith_factor_rel μ O H (fun s : St => s.1.keys=none) (fun K s => s.1.keys=some K) _ _
    (A.machine.runOracle A.time (ThresholdDec.paramsWord p)) _ rfl
  · intro K _ s hs q
    have hn : request p q s=none := by simp [request,hs]
    exact ⟨by simp [O,H,eager,hn],fun y hy => (keep p b S E k r bit q s hn y hy).trans hs⟩
  · intro s hs q
    cases h : request p q s with
    | none => exact Or.inl ⟨fun _ _ => by simp [O,H,eager,h],fun y hy => (keep _ _ _ _ _ _ _ _ _ h y hy).trans hs⟩
    | some L =>
      refine Or.inr ⟨?_,?_⟩
      · rw [show O q s=_ from draw p b S E k r bit q s L h,← PMF.bind_pure_comp]
        simp [μ,H,eager,h,Function.comp_def]
      · intro K _ y hy
        obtain rfl : y=install p K L s := by simpa [H,eager,h] using hy
        rfl

end Foundations.GenericThresholdDecC.KeyAverage
