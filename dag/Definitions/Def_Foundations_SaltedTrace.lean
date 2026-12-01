import Definitions.Def_Foundations_SaltedAdviceAmplification
import CslibFrontier.Probability.PMF.Event

/-! # One salted inversion trial after a previously exposed transcript
A deterministic adaptive query plan includes the final verification probe. Each round
has one independent tape word available for a fresh response. Spent tape positions at
cache hits are ignored. All calls use the same growing table. -/
namespace Foundations.SaltedTrace
open Cslib.Probability.PMF
variable {D S Y : Type} [DecidableEq D] [DecidableEq S] [DecidableEq Y]

abbrev Cache (D S Y : Type) := List ((D × S) × Y)
abbrev Plan (D S Y : Type) := List Y → D × S

def trace (next : Plan D S Y) (cache : Cache D S Y) (past : List Y) :
    List Y → Cache D S Y
  | [] => []
  | b::bs =>
    let k := next past
    let v := (cache.lookup k).getD b
    (k,v) :: trace next ((k,v)::cache) (v::past) bs

theorem length_trace (next : Plan D S Y) (cache : Cache D S Y) (past bs : List Y) :
    (trace next cache past bs).length=bs.length := by
  induction bs generalizing cache past with
  | nil => rfl
  | cons b bs ih => simp [trace,ih]

private theorem no_target (next : Plan D S Y) (z : D × S) (y : Y)
    (l r : Cache D S Y) (past bs : List Y)
    (agree : ∀ k ≠ z, l.lookup k=r.lookup k)
    (avoid : z ∉ (trace next l past bs).map Prod.fst) :
    trace next l past bs = trace next r past bs := by
  induction bs generalizing l r past with
  | nil => rfl
  | cons b bs ih =>
    simp only [trace,List.map_cons,List.mem_cons,not_or] at avoid
    have same := agree (next past) (Ne.symm avoid.1)
    simp only [trace,← same,List.cons.injEq,true_and]
    apply ih _ _ _ _ avoid.2
    intro k hk
    by_cases e : k=next past
    · subst k; simp
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr e,agree k hk]

theorem lookup_entry {A B : Type} [DecidableEq A] (l : List (A × B)) (k : A) (v : B)
    (h : l.lookup k=some v) : (k,v)∈l := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    by_cases eq : k=a
    · subst a; simp [List.lookup] at h; subst b; simp
    · simp [List.lookup,beq_eq_false_iff_ne.mpr eq] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem origin (next : Plan D S Y) (cache : Cache D S Y) (past bs : List Y)
    (entry : (D × S) × Y) (h : entry ∈ trace next cache past bs) :
    entry ∈ cache ∨ entry.2 ∈ bs := by
  induction bs generalizing cache past with
  | nil => simp [trace] at h
  | cons b bs ih =>
    let k := next past
    let v := (cache.lookup k).getD b
    have hd : (k,v) ∈ cache ∨ v=b := by
      cases e : cache.lookup k with
      | none => exact Or.inr (by simp [v,e])
      | some a =>
        left; change (k,(cache.lookup k).getD b) ∈ cache
        rw [e]; exact lookup_entry _ _ _ e
    change entry∈(k,v)::trace next ((k,v)::cache) (v::past) bs at h
    rcases List.mem_cons.mp h with eq | tail
    · subst entry; rcases hd with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons.mpr (Or.inl h))
    · rcases ih _ _ tail with old | fresh
      · rcases List.mem_cons.mp old with eq | old
        · subst entry; rcases hd with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons.mpr (Or.inl h))
        · exact Or.inl old
      · exact Or.inr (List.mem_cons_of_mem _ fresh)

def row (cache : Cache D S Y) (s : S) := cache.filter fun p => p.1.2=s

/-- A successful verification exposes one of four witnesses. The unprogrammed
trace is independent of the hidden password. -/
theorem witnesses (next : Plan D S Y) (cache : Cache D S Y) (x : D) (s : S)
    (y : Y) (bs : List Y) (win : ∃ w : D, ((w,s),y) ∈ trace next (((x,s),y)::cache) [] bs) :
    x ∈ ((trace next cache [] bs).map (fun e => e.1.1)) ∨
      y ∈ (row cache s).map Prod.snd ∨ y ∈ bs := by
  by_cases hit : (x,s) ∈ (trace next cache [] bs).map Prod.fst
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp hit
    exact Or.inl (List.mem_map.mpr ⟨e,he,congrArg Prod.fst eq⟩)
  · have eq := no_target next (x,s) y cache (((x,s),y)::cache) [] bs (by
      intro k hk; simp [List.lookup_cons,beq_eq_false_iff_ne.mpr hk,beq_eq_false_iff_ne.mpr hk.symm]) hit
    rw [← eq] at win
    obtain ⟨w,hw⟩ := win
    rcases origin next cache [] bs ((w,s),y) hw with old | coin
    · exact Or.inr (Or.inl (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨old,by simp⟩,rfl⟩))
    · exact Or.inr (Or.inr coin)

end Foundations.SaltedTrace
