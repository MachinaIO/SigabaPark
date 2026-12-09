import Definitions.Def_Foundations_Cascade_LazyChildren

/-! # Visiting the first matching cascade node

The table remains in order of insertion. A failed lookup allocates the node at
its exact ordinal. Independent completion of each finite child cache commutes
with a visit, even when the continuation observes every other node.
-/
namespace Foundations.Cascade.LazyWalk
open SigabaNeo Cslib

variable {K C D Y α β : Type} [DecidableEq K]

noncomputable def complete (realize : C → PMF D) :
    List (K × C) → (List (K × D) → PMF α) → PMF α
  | [], g => g []
  | (k,v)::tail,g => (realize v).bind fun f => complete realize tail (fun ts => g ((k,f)::ts))

noncomputable def walk (newCell : ℕ → PMF C) (readCell : C → PMF (Y × C)) (key : K) :
    ℕ → List (K × C) → (Y → List (K × C) → PMF α) → PMF α
  | j,[],g => (newCell j).bind fun v => (readCell v).bind fun z => g z.1 [(key,z.2)]
  | j,(k,v)::tail,g =>
    if key=k then (readCell v).bind fun z => g z.1 ((k,z.2)::tail)
    else walk newCell readCell key (j+1) tail (fun y ts => g y ((k,v)::ts))

theorem complete_bind (r : C → PMF D) (ts : List (K × C)) (g : List (K × D) → PMF α) (h : α → PMF β) :
    (complete r ts g).bind h = complete r ts (fun xs => (g xs).bind h) := by
  induction ts generalizing g with
  | nil => rfl
  | cons a ts ih => simp only [complete,PMF.bind_bind,ih]

theorem walk_bind (newCell : ℕ → PMF C) (rd : C → PMF (Y × C)) (key : K) (j : ℕ) (ts : List (K × C))
    (g : Y → List (K × C) → PMF α) (h : α → PMF β) :
    (walk newCell rd key j ts g).bind h = walk newCell rd key j ts (fun y xs => (g y xs).bind h) := by
  induction ts generalizing j g with
  | nil => simp only [walk,PMF.bind_bind]
  | cons a ts ih => unfold walk;split <;> simp only [PMF.bind_bind,ih]

theorem complete_swap (r : C → PMF D) (ts : List (K × C)) (d : PMF β)
    (g : β → List (K × D) → PMF α) :
    d.bind (fun y => complete r ts (g y)) = complete r ts (fun xs => d.bind (fun y => g y xs)) := by
  induction ts generalizing g with
  | nil => rfl
  | cons a ts ih =>
    simp only [complete]
    rw [PMF.bind_comm d (r a.2)]
    congr 1; funext y;exact ih _

theorem walk_apply (newCell : ℕ → PMF C) (rd : C → PMF (Y × C)) (key : K) (j : ℕ) (ts : List (K × C))
    (g : Y → List (K × C) → PMF α) :
    (walk newCell rd key j ts (fun y cs => PMF.pure (y,cs))).bind (fun z => g z.1 z.2) =
      walk newCell rd key j ts g := by rw [walk_bind]; simp

theorem walk_swap (newCell : ℕ → PMF C) (rd : C → PMF (Y × C)) (key : K) (j : ℕ) (ts : List (K × C))
    (d : PMF β) (g : β → Y → List (K × C) → PMF α) :
    walk newCell rd key j ts (fun y cs => d.bind (fun f => g f y cs)) =
      d.bind (fun f => walk newCell rd key j ts (g f)) := by
  rw [← walk_apply,PMF.bind_comm]
  congr 1;funext f;exact walk_apply .. 

theorem commute (newCell : ℕ → PMF C) (newFun : ℕ → PMF D)
    (rd : C → PMF (Y × C)) (ev : D → Y) (r : C → PMF D)
    (hn : ∀ j,(newCell j).bind r=newFun j)
    (hr : ∀ c,(rd c).bind (fun z => (r z.2).map (z.1,·))=(r c).map (fun f => (ev f,f)))
    (key : K) (j : ℕ) (ts : List (K × C)) (g : Y → List (K × D) → PMF α) :
    walk newCell rd key j ts (fun y cs => complete r cs (g y)) =
      complete r ts (fun fs => walk newFun (fun f => PMF.pure (ev f,f)) key j fs g) := by
  have H {γ : Type} (v : C) (g' : Y → D → PMF γ) :
      (rd v).bind (fun z => (r z.2).bind (g' z.1)) = (r v).bind (fun f => g' (ev f) f) := by
    have h := congrArg (fun μ : PMF (Y × D) => μ.bind (fun z => g' z.1 z.2)) (hr v)
    simpa only [PMF.bind_bind,PMF.bind_map,Function.comp_def] using h
  induction ts generalizing j g with
  | nil => simp only [walk,complete,PMF.pure_bind];rw [← hn,PMF.bind_bind];congr 1;funext v;exact H v (fun y f => g y [(key,f)])
  | cons a ts ih =>
    obtain ⟨k,v⟩ := a
    by_cases he : key=k
    · simp only [walk,complete,he,ite_true,PMF.pure_bind]
      exact H v (fun y f => complete r ts (fun fs => g y ((k,f)::fs)))
    · simp only [walk,he,ite_false,complete]
      rw [walk_swap newCell rd key (j+1) ts (r v) (fun f y cs => complete r cs (fun fs => g y ((k,f)::fs)))]
      congr 1;funext f
      exact ih (j+1) (fun y fs => g y ((k,f)::fs))

end Foundations.Cascade.LazyWalk
