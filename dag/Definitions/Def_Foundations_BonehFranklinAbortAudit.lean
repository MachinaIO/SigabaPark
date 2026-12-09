import Definitions.Def_Foundations_BonehFranklinNativePorts

/-! # The abort flag is determined by the terminal native transcript
Every recorded extraction and chosen challenge identity has a cache entry.
The completed simulator is live exactly when every extracted identity was
ordinary and the chosen target, if any, was marked. This holds across
repeated public lookups, malformed queries and continued queries after abort.
-/
namespace Foundations.BonehFranklin.AbortAudit
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
abbrev S := CompletedPorts.S
def targets (b : Bool) (n : IBE.GameState) := n.targets[if b then 1 else 0]?.toList
def cached {P : CP} (c : Cache P) (j : Word) := ∃ v, c.lookup j=some v
def clean {P : CP} (c : Cache P) (js : List Word) := ∀ j∈js, ∃ r, c.lookup j=some (some r)
def marked {P : CP} (c : Cache P) (js : List Word) := ∀ j∈js, c.lookup j=some none
def check {P : CP} (b : Bool) (n : IBE.GameState) (c : Cache P) (stopped : Bool) :=
  (∀ j∈n.keyed ++ targets b n, cached c j) ∧ (stopped=false ↔ clean c n.keyed ∧ marked c (targets b n))
def audit {P : CP} (b : Bool) (s : IndexedSimulator.State P) := check b s.native s.cache s.stopped

theorem get_info (P : CP) (idx : ℕ) (i : Word) (s : IndexedSimulator.State P)
    (z : Option (S P) × IndexedSimulator.State P) (hz : z∈(IndexedSimulator.get P idx i s).support) :
    z.2.cache.lookup i=some z.1 ∧
      (∀ j, cached s.cache j → z.2.cache.lookup j=s.cache.lookup j) ∧
      z.2.native=s.native ∧ z.2.stopped=s.stopped := by
  have cons (v : Option (S P)) (miss : s.cache.lookup i=none) (j : Word) (old : cached s.cache j) :
      ((i,v)::s.cache).lookup j=s.cache.lookup j := by
    have ne : j≠i := by rintro rfl;obtain ⟨u,h⟩ := old;simp [miss] at h
    simp [List.lookup,show (j==i)=false from beq_eq_false_iff_ne.mpr ne]
  unfold IndexedSimulator.get at hz
  cases hi : s.cache.lookup i with
  | some v =>
    simp only [hi,PMF.mem_support_pure_iff] at hz
    subst z;simp [hi]
  | none =>
    simp only [hi] at hz
    split at hz
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
      exact ⟨by simp [List.lookup],cons _ hi,rfl,rfl⟩
    · obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact ⟨by simp [List.lookup],cons _ hi,rfl,rfl⟩

theorem extend {P : CP} (b : Bool) (n : IBE.GameState) (c c' : Cache P) (s : Bool)
    (h : check b n c s) (same : ∀ j, cached c j → c'.lookup j=c.lookup j) :
    check b n c' s := by
  have eq (j) (hj : j∈n.keyed++targets b n) := same j (h.1 j hj)
  refine ⟨fun j hj => ?_,?_⟩
  · unfold cached;rw [eq j hj];exact h.1 j hj
  · rw [h.2]
    have ek : clean c n.keyed ↔ clean c' n.keyed := by
      unfold clean
      constructor <;> intro hx j hj <;> simpa only [eq j (List.mem_append_left _ hj)] using hx j hj
    have et : marked c (targets b n) ↔ marked c' (targets b n) := by
      unfold marked
      constructor <;> intro hx j hj <;> simpa only [eq j (List.mem_append_right _ hj)] using hx j hj
    exact and_congr ek et

theorem addKey {P : CP} (b : Bool) (n : IBE.GameState) (c : Cache P) (s : Bool)
    (i : Word) (v : Option (S P)) (hi : c.lookup i=some v) (h : check b n c s) :
    check b {n with keyed:=n.keyed++[i]} c (s || v.isNone) := by
  have t : targets b {n with keyed:=n.keyed++[i]}=targets b n := rfl
  refine ⟨?_,?_⟩
  · simp only [t,List.mem_append,List.mem_singleton]
    rintro j ((old|rfl)|target)
    · exact h.1 j (List.mem_append_left _ old)
    · exact ⟨v,hi⟩
    · exact h.1 j (List.mem_append_right _ target)
  · simp only [t,Bool.or_eq_false_iff,h.2,clean,List.mem_append,List.mem_singleton]
    cases v with
    | none =>
      simp only [Option.isNone_none,reduceCtorEq,and_false,false_iff]
      rintro ⟨hk,_⟩
      obtain ⟨r,hr⟩ := hk i (Or.inr rfl)
      simp [hi] at hr
    | some v =>
      simp only [Option.isNone_some,and_true]
      constructor
      · rintro ⟨hk,hm⟩
        exact ⟨fun j hj => hj.elim (hk j) (fun e => e ▸ ⟨v,hi⟩),hm⟩
      · rintro ⟨hk,hm⟩
        exact ⟨fun j hj => hk j (Or.inl hj),hm⟩

theorem challenge {P : CP} (b : Bool) (n : IBE.GameState) (c : Cache P) (s : Bool)
    (i j : Word) (v : Option (S P)) (hi : c.lookup (if b then j else i)=some v)
    (empty : targets b n=[]) (h : check b n c s) :
    check b {n with challenged:=true,targets:=[i,j]} c (s || v.isSome) := by
  let x := if b then j else i
  have t : targets b {n with challenged:=true,targets:=[i,j]}=[x] := by cases b <;> rfl
  refine ⟨?_,?_⟩
  · simp only [t,List.mem_append,List.mem_singleton]
    rintro u (old|rfl)
    · exact h.1 u (List.mem_append_left _ old)
    · exact ⟨v,hi⟩
  · simp only [t,Bool.or_eq_false_iff,h.2,empty,marked,List.not_mem_nil,false_implies,
      implies_true,and_true,List.mem_singleton,forall_eq]
    cases v <;> simp [x,hi]

theorem step (P : CP) (p : IBE.Params) (d : Ticket) (idx : ℕ) (b : Bool)
    (key : Option (S P) → Word) (enc : Option (S P) → Word → PMF Word)
    (q : Fin 3 × Word) (s : IndexedSimulator.State P) (inv : audit b s ∧ (s.native.challenged=false → s.native.targets=[]))
    (r : Word × IndexedSimulator.State P) (hr : r∈(CompletedPorts.reply P p d idx b key enc q s).support) :
    audit b r.2 ∧ (r.2.native.challenged=false → r.2.native.targets=[]) := by
  have info (pub : Bool) (i : Word) (z : Option (S P) × IndexedSimulator.State P)
      (hz : z∈(IndexedSimulator.get P idx i (record P pub i s)).support) :
      z.2.cache.lookup i=some z.1 ∧ check b s.native z.2.cache s.stopped ∧
        z.2.native=s.native ∧ z.2.stopped=s.stopped := by
    have h := get_info P idx i _ z hz
    cases pub <;> exact ⟨h.1,extend b _ _ _ _ inv.1 h.2.1,h.2.2⟩
  unfold CompletedPorts.reply at hr
  split at hr
  · split at hr
    · obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      obtain ⟨_,h,hn,hs⟩ := info true _ z hz
      simpa only [audit,hn,hs] using And.intro h inv.2
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hr;exact inv
  split at hr
  · split at hr
    · obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      obtain ⟨hi,h,_,_⟩ := info false _ z hz
      exact ⟨addKey b _ _ _ _ _ hi h,inv.2⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hr;exact inv
  split at hr
  · rename_i i m j n parse
    split at hr
    · rename_i ok
      obtain ⟨z,hz,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
      obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      obtain ⟨hi,h,_,_⟩ := info false _ z hz
      exact ⟨challenge b _ _ _ i j _ hi (by simp [targets,inv.2 ok.1]) h,by simp⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hr;exact inv
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hr;exact inv

theorem terminal (P : CP) (p : IBE.Params) (d : Ticket) (idx : ℕ) (b : Bool)
    (key : Option (S P) → Word) (enc : Option (S P) → Word → PMF Word)
    (A : Machine 3) (input : Word) (z : Word × IndexedSimulator.State P)
    (hz : z∈(A.runWith (CompletedPorts.reply P p d idx b key enc) input {}).support) :
    z.2.stopped=false ↔ clean z.2.cache z.2.native.keyed ∧ marked z.2.cache (targets b z.2.native) := by
  have h := ProbOracleComp.runWith_invariant (CompletedPorts.reply P p d idx b key enc)
    (fun s => audit b s ∧ (s.native.challenged=false → s.native.targets=[]))
    (fun q s hs w t ht => step P p d idx b key enc q s hs (w,t) ht)
    (A.machine.runOracle A.time input) {} (by cases b <;> simp [audit,check,clean,marked,targets])
    z.1 z.2 hz
  exact h.1.2
end Foundations.BonehFranklin.AbortAudit
