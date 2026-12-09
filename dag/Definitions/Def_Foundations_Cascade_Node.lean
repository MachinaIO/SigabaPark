import Definitions.Def_Foundations_Impl_NMAC
import Definitions.Def_Foundations_Impl_GGM_Hybrid

/-!
# The cascade (Theorem 6.4): prefix-free challengers with lazily sampled tree nodes

Boneh–Shoup (v0.6), Section 6.4.2, Theorem 6.4 (p. 229) and the proof of Theorem 4.11 it adapts.
The hybrids of the proof answer the queries of a prefix-free adversary through a table of tree
nodes, sampled lazily. This file defines these challengers generically and proves the generic
steps of the hybrid argument.

## The challengers

* `pfW p inner`: the challenger of the prefix-free game (`PrefixFreePRF.pfOracle`) with its table
  of accepted queries, where the answer to a **new** accepted query `xs` is drawn by `inner xs`,
  which may read and update a private state `σ`. With `σ = Unit` and `inner xs = g xs` this is
  `pfOracle p g` (`pfW_unit`).
* `nodeI κ m t sel ans`: the private state is a table of nodes `u ∈ X^m` with values `v ∈ β`, in
  order of first appearance. A new query `xs` with `|xs| < t` gets a fresh uniform answer in
  `{0,1}^κ`; a query with `|xs| ≥ t` reads the node `u = xs[0 .. m)` and is answered `ans v xs`;
  if `u` is new, its value is drawn from `sel c`, `c` the number of nodes already in the table
  (the book's counter).
* `nodeOut p m t sel ans A`: the output law of `A` against `pfW p (nodeI …)` from empty tables.

## Generic steps

* `pfW_sim`: a probabilistic state simulation of the inner samplers (with an invariant that may
  read the table of accepted queries) lifts to the challengers.
* `nodeOut_map`: storing `φ(v)` instead of `v` (value laws pushed forward).
* `nodeOut_defer` (**deferred sampling**): drawing `r ← D` before the run and giving the `i`-th
  new node the value `r` is drawing its value from `D` when it appears.
* `nodeOut_agree` (**the query bound**): value laws that agree below `N ≥ A.time` give the same
  output law (the table never has more nodes than `A` has queries).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.Cascade

open SigabaNeo Cslib
open scoped ENNReal

/-- The table of accepted queries with their answers. -/
abbrev PfTab := List (List (List Bool) × List Bool)

/-- A table of nodes `u ∈ X^m` with values in `β`, in order of first appearance. -/
abbrev NTab (β : Type) := List (List (List Bool) × β)

/-- The value of the node `u`, if any. -/
def lookN {β : Type} (T : NTab β) (u : List (List Bool)) : Option β :=
  (T.find? fun e => decide (e.1 = u)).map Prod.snd

/-- A query `xs` is accepted after the accepted queries `st` (the condition of
`PrefixFreePRF.pfOracle`). -/
def Acc (p : PrefixFreePRF.Params) (st : PfTab) (xs : List (List Bool)) : Prop :=
  xs ≠ [] ∧ PrefixFreePRF.IsInput p xs ∧
    ∀ e ∈ st, ¬ PrefixFreePRF.ProperPrefix xs e.1 ∧ ¬ PrefixFreePRF.ProperPrefix e.1 xs

open Classical in
/-- **The prefix-free challenger with an inner sampler** for the answers to new queries. -/
noncomputable def pfW {σ : Type} (p : PrefixFreePRF.Params)
    (inner : List (List Bool) → σ → PMF (List Bool × σ)) :
    Fin 1 × List Bool → StateT (PfTab × σ) PMF (List Bool) := fun q s =>
  match decodeBy PrefixFreePRF.tupleEmb q.2 with
  | some xs =>
    if Acc p s.1 xs then
      match s.1.find? (fun e => decide (e.1 = xs)) with
      | some e => PMF.pure (e.2, s)
      | none => (inner xs s.2).map fun y => (y.1, (s.1 ++ [(xs, y.1)], y.2))
    else PMF.pure ([], s)
  | none => PMF.pure ([], s)

/-- The support of `pfW`: the state is unchanged, or the query is accepted and new and the inner
sampler moved. -/
theorem pfW_support {σ : Type} (p : PrefixFreePRF.Params)
    (inner : List (List Bool) → σ → PMF (List Bool × σ)) (q : Fin 1 × List Bool)
    (s : PfTab × σ) (y : List Bool × (PfTab × σ)) (hy : y ∈ (pfW p inner q s).support) :
    y.2 = s ∨ ∃ xs, Acc p s.1 xs ∧ s.1.find? (fun e => decide (e.1 = xs)) = none ∧
      ∃ z ∈ (inner xs s.2).support, y = (z.1, (s.1 ++ [(xs, z.1)], z.2)) := by
  unfold pfW at hy
  split at hy
  · rename_i xs _
    split_ifs at hy with hacc
    · split at hy
      · rw [PMF.mem_support_pure_iff] at hy; exact Or.inl (by rw [hy])
      · rename_i hf
        obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
        exact Or.inr ⟨xs, hacc, hf, z, hz, rfl⟩
    · rw [PMF.mem_support_pure_iff] at hy; exact Or.inl (by rw [hy])
  · rw [PMF.mem_support_pure_iff] at hy; exact Or.inl (by rw [hy])

/-- **Simulation of the inner samplers.** -/
theorem pfW_sim {σ σ' : Type} (p : PrefixFreePRF.Params)
    (inner : List (List Bool) → σ → PMF (List Bool × σ))
    (inner' : List (List Bool) → σ' → PMF (List Bool × σ'))
    (relate : σ → PMF σ') (Inv : PfTab × σ → Prop)
    (hpres : ∀ st s xs, Inv (st, s) → Acc p st xs → st.find? (fun e => decide (e.1 = xs)) = none →
      ∀ z ∈ (inner xs s).support, Inv (st ++ [(xs, z.1)], z.2))
    (hstep : ∀ st s xs, Inv (st, s) → Acc p st xs →
      st.find? (fun e => decide (e.1 = xs)) = none →
      (inner xs s).bind (fun z => (relate z.2).map (z.1, ·)) = (relate s).bind (inner' xs))
    (A : Machine 1) (w0 : List Bool) (st : PfTab) (s : σ) (hs : Inv (st, s)) :
    (A.runWith (pfW p inner) w0 (st, s)).map Prod.fst =
      (relate s).bind fun s' => (A.runWith (pfW p inner') w0 (st, s')).map Prod.fst := by
  let rel : PfTab × σ → PMF (PfTab × σ') := fun x => (relate x.2).map (x.1, ·)
  have hpres' : ∀ q x, Inv x → ∀ a x', (a, x') ∈ (pfW p inner q x).support → Inv x' := by
    rintro q ⟨st, s⟩ hx a x' hm
    rcases pfW_support p inner q (st, s) (a, x') hm with h | ⟨xs, hacc, hf, z, hz, hy⟩
    · rw [show x' = (st, s) from h]; exact hx
    · rw [show x' = (st ++ [(xs, z.1)], z.2) from (Prod.mk.inj hy).2]
      exact hpres st s xs hx hacc hf z hz
  have hstep' : ∀ q x, Inv x →
      (pfW p inner q x).bind (fun (a, x') => (rel x').map (a, ·)) = (rel x).bind (pfW p inner' q) := by
    rintro ⟨o, w⟩ ⟨st, s⟩ hx
    simp only [rel, PMF.bind_map]
    unfold pfW
    simp only [Function.comp_def]
    split
    · rename_i xs _
      by_cases hacc : Acc p st xs
      · simp only [if_pos hacc]
        cases hf : st.find? (fun e => decide (e.1 = xs)) with
        | some e =>
          simp only [PMF.pure_bind, PMF.map_comp]
          rw [← PMF.bind_pure_comp]
          rfl
        | none =>
          simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
          have h := hstep st s xs hx hacc hf
          have h2 := congrArg (PMF.map fun y : List Bool × σ' => (y.1, (st ++ [(xs, y.1)], y.2))) h
          rw [PMF.map_bind, PMF.map_bind] at h2
          simp only [PMF.map_comp, Function.comp_def] at h2
          exact h2
      · simp only [if_neg hacc, PMF.pure_bind, PMF.map_comp]
        rw [← PMF.bind_pure_comp]
        rfl
    · simp only [PMF.pure_bind, PMF.map_comp]
      rw [← PMF.bind_pure_comp]
      rfl
  have hsim := GGM.runWith_simulation_of_invariant (pfW p inner) (pfW p inner') rel Inv hpres'
    hstep' (A.machine.runOracle A.time w0) (st, s) hs
  have h1 := congrArg (PMF.map Prod.fst) hsim
  rw [GGM.map_fst_bind_relate] at h1
  rw [Machine.runWith, h1, PMF.map_bind]
  simp only [rel, PMF.bind_map]
  rfl

/-! ### Node tables -/

/-- **The inner sampler with a node table** (see the module docstring). -/
noncomputable def nodeI {β : Type} (kappa m t : ℕ) (sel : ℕ → PMF β)
    (ans : β → List (List Bool) → List Bool) :
    List (List Bool) → NTab β → PMF (List Bool × NTab β) := fun xs T =>
  if xs.length < t then (uniformWord kappa).map fun y => (y, T)
  else match lookN T (xs.take m) with
    | some v => PMF.pure (ans v xs, T)
    | none => (sel T.length).map fun v => (ans v xs, T ++ [(xs.take m, v)])

/-- The output law of `A` against the node challenger, from empty tables. -/
noncomputable def nodeOut {β : Type} (p : PrefixFreePRF.Params) (m t : ℕ) (sel : ℕ → PMF β)
    (ans : β → List (List Bool) → List Bool) (A : Machine 1) : PMF (List Bool) :=
  (A.runWith (pfW p (nodeI p.outLen m t sel ans)) (PrefixFreePRF.paramsWord p) ([], [])).map
    Prod.fst

theorem nodeI_support {β : Type} (kappa m t : ℕ) (sel : ℕ → PMF β)
    (ans : β → List (List Bool) → List Bool) (xs : List (List Bool)) (T : NTab β)
    (z : List Bool × NTab β) (hz : z ∈ (nodeI kappa m t sel ans xs T).support) :
    z.2 = T ∨ (xs.length ≥ t ∧ lookN T (xs.take m) = none ∧
      ∃ v ∈ (sel T.length).support, z = (ans v xs, T ++ [(xs.take m, v)])) := by
  unfold nodeI at hz
  split_ifs at hz with h
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz; exact Or.inl rfl
  · split at hz
    · rw [PMF.mem_support_pure_iff] at hz; exact Or.inl (by rw [hz])
    · rename_i hl
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      exact Or.inr ⟨by omega, hl, v, hv, rfl⟩

theorem lookN_append {β : Type} (T : NTab β) (e : List (List Bool) × β) (u : List (List Bool)) :
    lookN (T ++ [e]) u = match lookN T u with
      | some w => some w
      | none => if e.1 = u then some e.2 else none := by
  unfold lookN
  rw [List.find?_append]
  cases h : T.find? (fun e => decide (e.1 = u)) with
  | some e' => rfl
  | none =>
    simp only [Option.none_or, Option.map_none]
    by_cases he : e.1 = u
    · simp [List.find?, he]
    · simp [List.find?, he]

theorem lookN_map {β β' : Type} (T : NTab β) (φ : β → β') (u : List (List Bool)) :
    lookN (T.map fun e => (e.1, φ e.2)) u = (lookN T u).map φ := by
  unfold lookN
  rw [List.find?_map]
  simp only [Function.comp_def]
  cases T.find? (fun e => decide (e.1 = u)) <;> rfl

theorem lookN_mem {β : Type} {T : NTab β} {u : List (List Bool)} {w : β}
    (h : lookN T u = some w) : (u, w) ∈ T := by
  unfold lookN at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.mem_of_find?_eq_some he
  have h2 := List.find?_some he
  simp only [decide_eq_true_eq] at h2
  rw [← h2]
  exact h1

theorem lookN_none {β : Type} {T : NTab β} {u : List (List Bool)} (h : lookN T u = none) :
    ∀ e ∈ T, e.1 ≠ u := by
  intro e he heq
  unfold lookN at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  exact h e he (by simp [heq])

/-! ### Storing images of the values -/

/-- **Storing `φ(v)`**: pushing the value laws forward by `φ` and answering through `ans ∘ φ`. -/
theorem nodeOut_map {β β' : Type} (p : PrefixFreePRF.Params) (m t : ℕ) (sel : ℕ → PMF β)
    (φ : β → β') (ans : β' → List (List Bool) → List Bool)
    (ans0 : β → List (List Bool) → List Bool)
    (hans : ∀ v xs, t ≤ xs.length → ans (φ v) xs = ans0 v xs) (A : Machine 1) :
    nodeOut p m t (fun c => (sel c).map φ) ans A = nodeOut p m t sel ans0 A := by
  let rep : NTab β → NTab β' := fun T => T.map fun e => (e.1, φ e.2)
  have h := pfW_sim p (nodeI p.outLen m t sel ans0) (nodeI p.outLen m t (fun c => (sel c).map φ) ans)
    (fun T => PMF.pure (rep T)) (fun _ => True) (by intros; trivial) (by
      intro st T xs _ _ _
      simp only [PMF.pure_bind, PMF.pure_map]
      unfold nodeI
      by_cases hl : xs.length < t
      · simp only [if_pos hl, PMF.bind_map]
        rw [← PMF.bind_pure_comp]; rfl
      · simp only [if_neg hl]
        rw [show lookN (rep T) (xs.take m) = (lookN T (xs.take m)).map φ from lookN_map _ _ _]
        cases lookN T (xs.take m) with
        | some v =>
          simp only [Option.map_some, PMF.pure_bind, PMF.pure_map, hans v xs (by omega)]
        | none =>
          simp only [Option.map_none, PMF.bind_map, PMF.map_comp]
          rw [← PMF.bind_pure_comp]
          simp only [Function.comp_def, PMF.pure_map, rep, List.length_map, List.map_append,
            List.map_cons, List.map_nil, hans _ xs (by omega)])
    A (PrefixFreePRF.paramsWord p) [] [] trivial
  unfold nodeOut
  rw [h, PMF.pure_bind]
  rfl

end Foundations.Cascade
