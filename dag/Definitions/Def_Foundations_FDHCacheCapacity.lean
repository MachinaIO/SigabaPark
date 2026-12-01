import Definitions.Def_Foundations_FDHRuntimeLookup
import Definitions.Def_Foundations_FDHRuntimePhaseLaw
import Definitions.Def_Foundations_FDHPublicClock

/-! # Finite root-cache capacity for the adaptive full-domain hash inverter
A transition either preserves the cache or prepends a single valid query and
a fresh digest-width root. Saturating the two-port host one entry above the
adversary clock preserves the full joint distribution, including its logs. -/
namespace Foundations.FDHCacheCapacity
open SigabaNeo Cslib ROM FDHROM FDHDynamicSlot FDHAdaptiveSlot FDHAdaptiveCacheView
open FDHAdaptiveGuess FDHTargetEmbedding ROMKDF.CacheEncoding
def Extends (h : ROM.Params) (q : Word) (s t : State) : Prop :=
  t.table=s.table ∨ ∃ v,q.length≤h.maxInput ∧ v.length=h.outLen ∧ t.table=(q,v)::s.table
private theorem normal (h : ROM.Params) (allow : Word → Bool) (f : Word → Word)
    (q : Fin 2 × Word) (s : State) (r : Word × State) (hr : r∈(simulated h allow f q s).support) :
    Extends h q.2 s r.2 := by
  rw [←drawLaw] at hr
  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  have len := BitString.length_of_mem_support_uniformList hv
  cases hp : isPublic q <;> by_cases hl : q.2.length≤h.maxInput <;> cases ha : allow q.2 <;>
    cases look : s.table.lookup q.2 <;> simp [draw,supply,hp,hl,ha,look,Extends,program,record,len]

theorem step (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y : Word)
    (q : Fin 2 × Word) (s : Store) (r : Word × Store)
    (hr : r∈(FDHDynamicSlot.host h allow f y q s).support) : Extends h q.2 s.2 r.2.2 := by
  obtain ⟨p,s⟩ := s
  cases p with
  | failed => simp [FDHDynamicSlot.host] at hr;subst r;exact Or.inl rfl
  | waiting j => cases j with
    | zero =>
      simp only [FDHDynamicSlot.host] at hr
      split at hr <;> rw [PMF.mem_support_pure_iff] at hr <;> subst r <;> exact Or.inl rfl
    | succ j =>
      obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact normal h allow f q s z hz
  | planted m =>
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    unfold handler at hz
    split at hz
    · split at hz
      · rw [PMF.mem_support_pure_iff] at hz;subst z;exact Or.inl rfl
      · split at hz <;> rw [PMF.mem_support_pure_iff] at hz <;> subst z <;> exact Or.inl rfl
    · exact normal h allow f q s z hz

def count (s : Store) := s.2.table.length
noncomputable def capped (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y : Word) (N : ℕ)
    (q : Fin 2 × Word) (s : Store) := if count s<N then FDHDynamicSlot.host h allow f y q s else PMF.pure ([],s)

private theorem counts (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y : Word)
    (q : Fin 2 × Word) (s : Store) (r : Word × Store) (hr : r∈(FDHDynamicSlot.host h allow f y q s).support) :
    count s≤count r.2 ∧ count r.2≤count s+1 := by
  rcases step h allow f y q s r hr with eq | ⟨v,_,_,eq⟩ <;> simp [count,eq]

theorem execution (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y : Word)
    (j : ℕ) (A : Machine 2) (input : Word) :
    A.runWith (capped h allow f y (A.time+1)) input (.waiting j,empty) =
    A.runWith (FDHDynamicSlot.host h allow f y) input (.waiting j,empty) := by
  let O := capped h allow f y (A.time+1)
  let J := FDHDynamicSlot.host h allow f y
  let G := fun s => count s<A.time+1
  have keepO (q : Fin 2 × Word) (s : Store) (bad : ¬G s) : O q s=PMF.pure ([],s) := if_neg bad
  have same := PRFMAC.runWith_agree O J G
    (by intro q s bad r hr;rw [keepO q s bad,PMF.mem_support_pure_iff] at hr;exact hr ▸ bad)
    (by intro q s bad r hr;exact fun ok => bad (lt_of_le_of_lt (counts h allow f y q s r hr).1 ok))
    (by intro q s good r _;rw [show O q s=J q s from if_pos good])
    (A.machine.runOracle A.time input) (Phase.waiting j,empty)
  have bound (F : Fin 2 × Word → StateT Store PMF Word)
      (grow : ∀ q s r,r∈(F q s).support → count r.2≤count s+1)
      (r : Word × Store) (hr : r∈(A.runWith F input (.waiting j,empty)).support) : G r.2 := by
    apply Nat.lt_succ_of_le
    rw [←Nat.zero_add A.time]
    change count r.2≤count (Phase.waiting j,empty)+A.time
    apply OracleComp.IsCostBounded.measure_le (A.machine.query_bounds_runOracle A.time input).1 _ count _ hr
    intro q s a t ht
    cases q with
    | inr q => exact grow q s (a,t) ht
    | inl k =>
      change (a,t)∈(StateT.lift (ProbComp.unifOracle k) s).support at ht
      simp only [StateT.lift,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
        PMF.mem_support_bind_iff,PMF.mem_support_pure_iff,Prod.mk.injEq] at ht
      obtain ⟨_,_,_,rfl⟩ := ht
      simp
  have bJ := bound J (fun q s r hr => (counts h allow f y q s r hr).2)
  have bO := bound O (by
    intro q s r hr
    by_cases g : G s
    · rw [show O q s=J q s from if_pos g] at hr;exact (counts h allow f y q s r hr).2
    · rw [keepO q s g,PMF.mem_support_pure_iff] at hr;simp [hr])
  change A.runWith O input _=A.runWith J input _
  ext r
  by_cases ok : G r.2
  · exact same r ok
  · rw [(PMF.apply_eq_zero_iff ..).mpr (fun hr => ok (bO r hr)),
        (PMF.apply_eq_zero_iff ..).mpr (fun hr => ok (bJ r hr))]
def Valid (h : ROM.Params) (N : ℕ) (s : Store) :=
  FDHDynamicExtraction.Good s ∧ count s≤N ∧ ∀ e∈s.2.table,e.1.length≤h.maxInput ∧ e.2.length=h.outLen

theorem initial (h : ROM.Params) (N j : ℕ) : Valid h N (.waiting j,empty) := by
  simp [Valid,FDHDynamicExtraction.Good,count,empty]

theorem keep (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y : Word) (N : ℕ)
    (q : Fin 2 × Word) (s : Store) (good : Valid h N s) (r : Word × Store)
    (hr : r∈(capped h allow f y N q s).support) : Valid h N r.2 := by
  unfold capped at hr
  split at hr
  next active =>
    refine ⟨FDHDynamicExtraction.keep h allow f y q s good.1 r hr,
      (counts h allow f y q s r hr).2.trans active,?_⟩
    rcases step h allow f y q s r hr with eq | ⟨v,hq,hv,eq⟩
    · simpa [eq] using good.2.2
    · simpa [eq] using And.intro (And.intro hq hv) good.2.2
  next => rw [PMF.mem_support_pure_iff] at hr;subst r;exact good

theorem entriesFit (h : ROM.Params) (N : ℕ) (s : Store) (ok : Valid h N s) :
    ∀ e∈entries s.2,GGMHM.EntOK (entryCap h) e := by
  intro e he
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  obtain ⟨hx,hy⟩ := ok.2.2 z hz
  unfold GGMHM.EntOK GGM.encE entryCap
  rw [PRFMAC.length_three]
  simp only [List.length_singleton];omega

theorem bytes (h : ROM.Params) (N : ℕ) (s : Store) (ok : Valid h N s) :
    (cache s.2).length≤N*(2*entryCap h+1) := by
  have b := Cascade.RedLookup.length_tableWord _ _ (entriesFit h N s ok)
  exact b.trans (Nat.mul_le_mul_right _ (by simpa [entries,count] using ok.2.1))

end Foundations.FDHCacheCapacity
