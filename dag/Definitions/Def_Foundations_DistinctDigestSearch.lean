import Definitions.Def_Foundations_DistinctDigestSampler

/-! Deterministic witness extraction in Lemma 8.2. Compute each sampled
digest once. Examine unordered pairs until finding equal digests on distinct
messages. The second component counts the pair comparisons actually made. -/
namespace Foundations.DistinctDigestSearch
open SigabaNeo Cslib DistinctDigest

abbrev Result (α : Type) := Option (α × α) × ℕ

def matchHead {α β : Type} [DecidableEq α] [DecidableEq β] (e : α × β) :
    List (α × β) → Result α
  | [] => (none,0)
  | r::rs =>
    if e.1 ≠ r.1 ∧ e.2 = r.2 then (some (e.1,r.1),1)
    else let (out,c) := matchHead e rs; (out,c+1)

def scan {α β : Type} [DecidableEq α] [DecidableEq β] : List (α × β) → Result α
  | [] => (none,0)
  | e::rs =>
    let (out,c) := matchHead e rs
    match out with
    | some pair => (some pair,c)
    | none => let (v,d) := scan rs; (v,c+d)

theorem head_spec {α β : Type} [DecidableEq α] [DecidableEq β] (e : α × β) (xs : List (α × β)) :
    ((matchHead e xs).1 = none ↔ ∀ r ∈ xs, ¬(e.1 ≠ r.1 ∧ e.2 = r.2)) ∧
    (∀ v, (matchHead e xs).1 = some v → ∃ r ∈ xs, v = (e.1,r.1) ∧ e.1 ≠ r.1 ∧ e.2 = r.2) ∧
    (matchHead e xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [matchHead]
  | cons r rs ih =>
    by_cases h : e.1 ≠ r.1 ∧ e.2 = r.2
    · simp [matchHead,h]
    · simp only [matchHead,h,ite_false,List.mem_cons,List.length_cons]
      refine ⟨?_,?_,by omega⟩
      · rw [ih.1]
        constructor
        · intro f t ht; rcases ht with rfl | ht
          · exact h
          · exact f t ht
        · exact fun f t ht => f t (Or.inr ht)
      · intro v hv
        obtain ⟨t,ht,hv,he⟩ := ih.2.1 v hv
        exact ⟨t,Or.inr ht,hv,he⟩

def valid {α β : Type} (xs : List (α × β)) (v : α × α) : Prop :=
  v.1 ≠ v.2 ∧ ∃ d, (v.1,d) ∈ xs ∧ (v.2,d) ∈ xs

theorem scan_spec {α β : Type} [DecidableEq α] [DecidableEq β] (xs : List (α × β)) :
    ((scan xs).1 = none ↔ ¬ ∃ v, valid xs v) ∧
    (∀ v, (scan xs).1 = some v → valid xs v) ∧
    2*(scan xs).2 ≤ xs.length*(xs.length-1) := by
  induction xs with
  | nil => simp [scan,valid]
  | cons e rs ih =>
    obtain ⟨nof,yes,cost⟩ := head_spec e rs
    have bound := ih.2.2
    have ar : rs.length * (rs.length-1) + 2*rs.length = (rs.length+1)*rs.length := by
      cases rs.length <;> simp [Nat.succ_mul,Nat.mul_succ] <;> omega
    have tail (v) (hv : valid rs v) : valid (e::rs) v := by
      obtain ⟨h,d,ha,hb⟩ := hv
      exact ⟨h,d,List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb⟩
    cases hh : (matchHead e rs).1 with
    | some v =>
      obtain ⟨r,hr,rfl,hn,he⟩ := yes v hh
      have hv : valid (e::rs) (e.1,r.1) := by
        refine ⟨hn,e.2,by simp,?_⟩
        rw [he]; exact List.mem_cons_of_mem _ (by simpa using hr)
      simp only [scan,hh,List.length_cons,Nat.add_sub_cancel]
      exact ⟨by simp [show ∃ v, valid (e::rs) v from ⟨_,hv⟩],by simpa using hv,by omega⟩
    | none =>
      have nh := nof.mp hh
      have back (v : α × α) (hv : valid (e::rs) v) : valid rs v := by
        obtain ⟨hn,d,ha,hb⟩ := hv
        rcases List.mem_cons.mp ha with ea | ta <;> rcases List.mem_cons.mp hb with eb | tb
        · exact (hn (congrArg Prod.fst (ea.trans eb.symm))).elim
        · subst e; exact (nh (v.2,d) tb ⟨hn,rfl⟩).elim
        · subst e; exact (nh (v.1,d) ta ⟨hn.symm,rfl⟩).elim
        · exact ⟨hn,d,ta,tb⟩
      simp only [scan,hh,List.length_cons,Nat.add_sub_cancel]
      exact ⟨ih.1.trans (not_congr ⟨fun ⟨v,h⟩ => ⟨v,tail v h⟩,fun ⟨v,h⟩ => ⟨v,back v h⟩⟩),
        fun v h => tail v (ih.2.1 v h),by omega⟩

def table {α β : Type} {k : ℕ} (H : α → β) (v : Fin k → α) : List (α × β) :=
  List.ofFn (fun i => (v i,H (v i)))

theorem found {α β : Type} [DecidableEq α] [DecidableEq β] {k : ℕ} (H : α → β) (v : Fin k → α) :
    ((scan (table H v)).1.isSome = true ↔ collision H v) ∧
    (∀ a b, (scan (table H v)).1 = some (a,b) → a ≠ b ∧ H a = H b) ∧
    (table H v).length = k ∧ 2*(scan (table H v)).2 ≤ k*(k-1) := by
  obtain ⟨hn,hs,hc⟩ := scan_spec (table H v)
  have hlen : (table H v).length = k := List.length_ofFn
  have mem (a : α) (d : β) : (a,d) ∈ table H v ↔ ∃ i, v i = a ∧ H (v i) = d := by
    simp [table,List.mem_ofFn,Prod.mk.injEq]
  have ex : (∃ pair, valid (table H v) pair) ↔ collision H v := by
    constructor
    · rintro ⟨⟨a,b⟩,ne,d,ha,hb⟩
      obtain ⟨i,rfl,hi⟩ := (mem _ _).1 ha
      obtain ⟨j,rfl,hj⟩ := (mem _ _).1 hb
      exact ⟨i,j,ne,hi.trans hj.symm⟩
    · rintro ⟨i,j,hn,eq⟩
      exact ⟨(v i,v j),hn,_,(mem _ _).2 ⟨i,rfl,rfl⟩,(mem _ _).2 ⟨j,rfl,eq.symm⟩⟩
  refine ⟨?_,?_,hlen,by simpa only [hlen] using hc⟩
  · rw [Option.isSome_iff_ne_none,← ex]
    exact hn.not.trans Classical.not_not
  · intro a b h
    obtain ⟨ne,d,ha,hb⟩ := hs (a,b) h
    obtain ⟨i,rfl,hi⟩ := (mem _ _).1 ha
    obtain ⟨j,rfl,hj⟩ := (mem _ _).1 hb
    exact ⟨ne,hi.trans hj.symm⟩

end Foundations.DistinctDigestSearch
