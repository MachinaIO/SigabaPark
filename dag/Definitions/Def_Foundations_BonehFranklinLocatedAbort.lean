import Definitions.Def_Foundations_BonehFranklinAbortAudit

/-! # A completed transcript passes exactly its chosen first-lookup index
The terminal marker is unique, insertion-only, and indexed from the oldest
cache entry. The native challenger excludes every keyed identity from the
targets. These properties turn the online abort flag into a terminal check
on the ordinary history for every transcript with a legal challenge.
-/
namespace Foundations.BonehFranklin.LocatedAbort
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open CompletedPorts (S)
def history {P : CP} (c : Cache P) := (c.map Prod.fst).reverse
def ordered {P : CP} (idx : ℕ) : Cache P → Prop
  | [] => True
  | (i,v)::cs => i∉cs.map Prod.fst ∧ (v.isNone=true ↔ cs.length=idx) ∧ ordered idx cs

theorem lookup {P : CP} (idx : ℕ) (cs : Cache P) (ord : ordered idx cs) (i : Word) :
    cs.lookup i=some none ↔ (history cs)[idx]?=some i := by
  induction cs with
  | nil => simp [history]
  | cons x cs ih =>
    rcases x with ⟨j,v⟩
    obtain ⟨fresh,mark,ord⟩ := ord
    have len : (history cs).length=cs.length := by simp [history]
    have order : history ((j,v)::cs)=history cs++[j] := by simp [history]
    rw [order]
    by_cases past : idx<cs.length
    · rw [List.getElem?_append_left (len ▸ past)]
      by_cases same : i=j
      · subst i
        have hv : v≠none := fun h => by have he := mark.mp (by simp [h]);omega
        have miss : (history cs)[idx]?≠some j := fun he => fresh (by
          simpa [history] using List.mem_of_getElem? he)
        simp [List.lookup,hv,miss]
      · simpa [List.lookup,show (i==j)=false from beq_eq_false_iff_ne.mpr same] using ih ord
    · rw [List.getElem?_append_right (by omega)]
      by_cases now : cs.length=idx
      · have hv : v=none := Option.isNone_iff_eq_none.mp (mark.mpr now)
        have miss : cs.lookup i≠some none := fun h => by
          have hz := (ih ord).mp h
          have eqn : (history cs)[idx]?=none := List.getElem?_eq_none (by omega)
          rw [eqn] at hz
          contradiction
        by_cases e : i=j
        · subst i;simp [List.lookup,hv,now,len]
        · simp [List.lookup,beq_eq_false_iff_ne.mpr e,hv,miss,now,len,e,Ne.symm e]
      · have no : v≠none := fun hv => now (mark.mp (by simp [hv]))
        have miss : cs.lookup i≠some none := fun h => by
          have hz := (ih ord).mp h
          have eqn : (history cs)[idx]?=none := List.getElem?_eq_none (by omega)
          rw [eqn] at hz
          contradiction
        have big : [j][idx-(history cs).length]?=none := List.getElem?_eq_none (by simp;omega)
        rw [big]
        by_cases e : i=j
        · subst i;simp [List.lookup,no]
        · simp [List.lookup,beq_eq_false_iff_ne.mpr e,miss]

theorem get_order {P : CP} (idx : ℕ) (i : Word) (s : IndexedSimulator.State P) (ord : ordered idx s.cache)
    (z : Option (S P) × IndexedSimulator.State P) (hz : z∈(IndexedSimulator.get P idx i s).support) :
    ordered idx z.2.cache := by
  unfold IndexedSimulator.get at hz
  cases hit : s.cache.lookup i with
  | some v => simp only [hit,PMF.mem_support_pure_iff] at hz;subst z;exact ord
  | none =>
    have fresh : i∉s.cache.map Prod.fst := by
      intro hm
      obtain ⟨u,hu,he⟩ := List.mem_map.mp hm
      have hk : (s.cache.lookup i).isSome := List.lookup_isSome_iff.mpr ⟨u,hu,beq_iff_eq.mpr he.symm⟩
      simp [hit] at hk
    simp only [hit] at hz
    split at hz
    · rename_i now;obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
      exact ⟨fresh,by simp [now],ord⟩
    · rename_i later;obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact ⟨fresh,by simp [later],ord⟩

def disjoint (n : IBE.GameState) := ∀ i∈n.keyed, i∉n.targets

theorem good_step (P : CP) (p : IBE.Params) (d : Ticket) (idx : ℕ) (b : Bool)
    (key : Option (S P) → Word) (enc : Option (S P) → Word → PMF Word)
    (q : Fin 3 × Word) (s : IndexedSimulator.State P) (good : ordered idx s.cache ∧ disjoint s.native)
    (r : Word × IndexedSimulator.State P) (hr : r∈(CompletedPorts.reply P p d idx b key enc q s).support) :
    ordered idx r.2.cache ∧ disjoint r.2.native := by
  have info (pub : Bool) (i : Word) (z : Option (S P) × IndexedSimulator.State P)
      (hz : z∈(IndexedSimulator.get P idx i (record P pub i s)).support) :
      ordered idx z.2.cache ∧ z.2.native=s.native := by
    have ho : ordered idx (record P pub i s).cache := by cases pub <;> exact good.1
    refine ⟨get_order idx _ _ ho _ hz,?_⟩
    exact (AbortAudit.get_info P idx _ _ _ hz).2.2.1.trans (by cases pub <;> rfl)
  unfold CompletedPorts.reply at hr
  split at hr
  · split at hr
    · obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      obtain ⟨hc,hn⟩ := info true _ z hz
      exact ⟨hc,hn ▸ good.2⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hr;exact good
  split at hr
  · split at hr
    · rename_i legal
      obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      refine ⟨(info false _ z hz).1,?_⟩
      intro i hi
      rcases List.mem_append.mp hi with old|now
      · exact good.2 i old
      · obtain rfl := List.mem_singleton.mp now
        exact legal.2
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hr;exact good
  split at hr
  · rename_i i m j n parse
    split at hr
    · rename_i legal
      obtain ⟨z,hz,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
      obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      refine ⟨(info false _ z hz).1,?_⟩
      intro u hu mem
      change u∈[i,j] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · exact legal.2.2.2.2.2.2.1 hu
      · exact legal.2.2.2.2.2.2.2 hu
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hr;exact good
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hr;exact good

theorem located (P : CP) (p : IBE.Params) (d : Ticket) (idx : ℕ) (b : Bool)
    (key : Option (S P) → Word) (enc : Option (S P) → Word → PMF Word)
    (A : Machine 3) (input : Word) (z : Word × IndexedSimulator.State P)
    (hz : z∈(A.runWith (CompletedPorts.reply P p d idx b key enc) input {}).support)
    (i : Word) (chosen : z.2.native.targets[if b then 1 else 0]?=some i) :
    z.2.stopped=false ↔ (history z.2.cache)[idx]?=some i := by
  have good := ProbOracleComp.runWith_invariant (CompletedPorts.reply P p d idx b key enc)
    (fun s => ordered idx s.cache ∧ disjoint s.native) (fun q s hs w t ht => good_step P p d idx b key enc q s hs (w,t) ht)
    (A.machine.runOracle A.time input) {} (by simp [ordered,disjoint]) z.1 z.2 hz
  have audit := ProbOracleComp.runWith_invariant (CompletedPorts.reply P p d idx b key enc)
    (fun s => AbortAudit.audit b s ∧ (s.native.challenged=false → s.native.targets=[]))
    (fun q s hs w t ht => AbortAudit.step P p d idx b key enc q s hs (w,t) ht)
    (A.machine.runOracle A.time input) {} (by cases b <;> simp [AbortAudit.audit,AbortAudit.check,AbortAudit.clean,AbortAudit.marked,AbortAudit.targets])
    z.1 z.2 hz
  have ts : AbortAudit.targets b z.2.native=[i] := by simp [AbortAudit.targets,chosen]
  rw [audit.1.2,ts]
  simp only [AbortAudit.marked,List.mem_singleton,forall_eq]
  rw [←lookup idx z.2.cache good.1 i]
  refine ⟨And.right, fun mark => ⟨?_,mark⟩⟩
  intro j hj
  obtain ⟨v,hv⟩ := audit.1.1 j (List.mem_append_left _ hj)
  cases v with
  | some r => exact ⟨r,hv⟩
  | none =>
    have hi := (lookup idx z.2.cache good.1 i).mp mark
    have hj' := (lookup idx z.2.cache good.1 j).mp hv
    have same := Option.some.inj (hi.symm.trans hj')
    exact False.elim (good.2 j hj (same ▸ List.mem_of_getElem? chosen))
end Foundations.BonehFranklin.LocatedAbort
