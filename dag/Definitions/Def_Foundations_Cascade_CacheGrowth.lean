import Definitions.Def_Foundations_Cascade_CacheLookup

/-! # Growth of the adaptive cascade tables

A single query adds at most one node and at most one child per random node.
The budget counts new accepted queries, including short queries.
-/
namespace Foundations.Cascade.CacheGrowth
open SigabaNeo Cslib LazyChildren LazySim LazyWalk CacheLookup NMAC

theorem cells_mono {n k t : ℕ} {v : Cell} (h : CellsOK n k t v) : CellsOK n k (t+1) v := by
  cases v with
  | inl T => exact ⟨h.1.trans (Nat.le_succ _),h.2⟩
  | inr o => cases o <;> exact h

theorem fresh_ok (p : PRF.Params) (pos j t : ℕ) (c : Cell) (h : c ∈ (fresh p pos j).support) :
    CellsOK p.inLen p.keyLen t c := by
  unfold fresh at h
  split at h
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp h; trivial
  · split at h
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp h; simp [randomCell,CellsOK]
    · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
      exact (BitString.length_of_mem_support_uniformList hw).le

theorem read_ok (p : PRF.Params) (F : Word → Word → Word) (V : Word → Word)
    (x : Word) (hx : x.length ≤ p.inLen) (t : ℕ) (v : Cell) (hv : CellsOK p.inLen p.keyLen t v)
    (z : Word × Cell) (hz : z ∈ (read p F V x v).support) : CellsOK p.inLen p.keyLen (t+1) z.2 := by
  cases v with
  | inr o =>
    cases o <;> obtain rfl := (PMF.mem_support_pure_iff ..).mp hz <;> exact hv
  | inl T =>
    simp only [LazyChildren.read] at hz
    split at hz
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
      exact cells_mono hv
    · obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      obtain ⟨hl,he⟩ := hv
      constructor
      · simpa using Nat.succ_le_succ hl
      · intro a ha
        rcases List.mem_append.mp ha with ha|ha
        · exact he a ha
        · obtain rfl := List.mem_singleton.mp ha
          exact ⟨hx,(BitString.length_of_mem_support_uniformList hy).le⟩

/-- A postcondition on a continuation can be proved by checking its input after the walk. -/
theorem walk_growth {K C Y α : Type} [DecidableEq K] (mk : ℕ → PMF C) (rd : C → PMF (Y × C))
    (P Q : K × C → Prop) (key : K) (hm : ∀ j v, v ∈ (mk j).support → P (key,v))
    (hmono : ∀ e, P e → Q e) (hr : ∀ k v, P (k,v) → ∀ z ∈ (rd v).support, Q (k,z.2))
    (ts : List (K × C)) (h : ∀ e∈ts,P e) (j : ℕ) (g : Y → List (K × C) → PMF α)
    (S : α → Prop) (hg : ∀ y ns, ns.length ≤ ts.length+1 → (∀ e∈ns,Q e) → ∀ a ∈ (g y ns).support,S a) :
    ∀ a ∈ (walk mk rd key j ts g).support, S a := by
  induction ts generalizing j g with
  | nil =>
    intro a ha
    obtain ⟨v,hv,ha⟩ := (PMF.mem_support_bind_iff ..).mp ha
    obtain ⟨z,hz,ha⟩ := (PMF.mem_support_bind_iff ..).mp ha
    apply hg z.1 [(key,z.2)] (by simp) _ a ha
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact hr key v (hm j v hv) z hz
  | cons e ts ih =>
    obtain ⟨k,v⟩ := e
    have hp := h (k,v) (by simp)
    have ht := fun e (he : e∈ts) => h e (List.mem_cons_of_mem _ he)
    by_cases he : key=k
    · subst k
      intro a ha
      simp only [walk,ite_true] at ha
      obtain ⟨z,hz,ha⟩ := (PMF.mem_support_bind_iff ..).mp ha
      apply hg z.1 ((key,z.2)::ts) (by simp) _ a ha
      intro e hh
      rcases List.mem_cons.mp hh with rfl|hh
      · exact hr key v hp z hz
      · exact hmono _ (ht _ hh)
    · rw [walk,if_neg he]
      apply ih ht
      intro y ns hn hns
      apply hg y ((k,v)::ns)
      · simp only [List.length_cons]; omega
      · intro e hh
        rcases List.mem_cons.mp hh with rfl|hh
        · exact hmono _ hp
        · exact hns _ hh

theorem inner_growth (p : PRF.Params) (F : Word → Word → Word) (V : Word → Word)
    (ell t level pos : ℕ) (xs : List Word) (hl : xs.length ≤ ell)
    (hw : ∀ x∈xs,x.length = p.inLen) (ts : Nodes) (h : NodesOK ell p.inLen p.keyLen t ts)
    (z : Word × Nodes) (hz : z ∈ (inner p F V level pos xs ts).support) :
    NodesOK ell p.inLen p.keyLen (t+1) z.2 := by
  obtain ⟨hlen,hcells⟩ := h
  unfold LazySim.inner at hz
  split at hz
  · obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact ⟨hlen.trans (Nat.le_succ _),fun e he => ⟨(hcells e he).1,cells_mono (hcells e he).2⟩⟩
  · rename_i hlong
    let key := xs.take level
    have hkey : key.length ≤ ell ∧ ∀ x∈key, x.length ≤ p.inLen :=
      ⟨(by simpa [key,List.length_take] using (Nat.min_le_right level xs.length).trans hl),fun x hx => (hw x (List.mem_of_mem_take hx)).le⟩
    have hidx : level < xs.length := by omega
    have hx : (xs.getD level []).length ≤ p.inLen := by
      rw [List.getD_eq_getElem _ _ hidx]
      exact (hw _ (List.getElem_mem hidx)).le
    let P := fun (b : ℕ) (e : List Word × Cell) =>
      (e.1.length ≤ ell ∧ ∀ x∈e.1,x.length ≤ p.inLen) ∧ CellsOK p.inLen p.keyLen b e.2
    apply walk_growth (fresh p pos) (read p F V (xs.getD level [])) (P t) (P (t+1)) key
      (fun j v hv => ⟨hkey,fresh_ok _ _ _ _ _ hv⟩)
      (fun _ he => ⟨he.1,cells_mono he.2⟩)
      (fun _ _ he z hz => ⟨he.1,read_ok _ _ _ _ hx _ _ he.2 z hz⟩)
      ts hcells 0 _ (fun z : Word × Nodes => NodesOK ell p.inLen p.keyLen (t+1) z.2) _ z hz
    intro y ns hlen' hns a ha
    obtain rfl := (PMF.mem_support_pure_iff ..).mp ha
    exact ⟨hlen'.trans (Nat.succ_le_succ hlen),hns⟩

/-- Starting with empty tables, every reachable node table fits the public time budget. -/
theorem run_growth (p : PRF.Params) (F : Word → Word → Word) (V : Word → Word)
    (ell s level pos : ℕ) (A : Machine 1) (pw : Word) (z : Word × (PfTab × Nodes))
    (hz : z ∈ (A.runWith (pfW (cp p ell s) (LazySim.inner p F V level pos)) pw ([],[])).support) :
    NodesOK ell p.inLen p.keyLen z.2.1.length z.2.2 ∧ z.2.1.length ≤ A.time := by
  let O := pfW (cp p ell s) (LazySim.inner p F V level pos)
  let count := fun (st : PfTab × Nodes) => st.1.length
  let Inv := fun (st : PfTab × Nodes) => NodesOK ell p.inLen p.keyLen st.1.length st.2
  have h := GGM.final_mono O count Inv (by
    intro q st hs y hy
    rcases pfW_support _ _ _ _ _ hy with h | ⟨xs,hacc,_,z,hz,rfl⟩
    · rw [h]; exact ⟨hs,Nat.le_succ _⟩
    · simp only [Inv,count,List.length_append,List.length_singleton]
      exact ⟨inner_growth p F V ell _ level pos xs hacc.2.1.1 hacc.2.1.2 st.2 hs z hz,le_rfl⟩)
    A pw ([],[]) (by simp [Inv,NodesOK]) z hz
  simpa [Inv,count] using h

end Foundations.Cascade.CacheGrowth
