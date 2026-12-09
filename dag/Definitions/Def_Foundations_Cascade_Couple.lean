import Definitions.Def_Foundations_Cascade_Eager

/-!
# The cascade (Theorem 6.4): exact queries at the node level get fresh answers

Boneh–Shoup (v0.6), proof of Theorem 6.4 (p. 229). Hybrid `j` of the proof answers a query
`xs` with `|xs| ≥ j` through the key `k_u` of its node `u = xs[0 .. j)`: `F*(k_u, xs[j ..])`; a
query of length exactly `j` is answered `k_u` itself. The adversary `B` that plants its challenge
at a node cannot answer such a query (it does not know the key), so the hybrid is first rewritten:

* `nodeOut_exact` (**prefix-freeness**): answering the queries of length exactly `j` with fresh
  uniform values, without creating their node, does not change the output law. A node `u`
  created by an exact query `u` is never read again: a later query with prefix `u` is either `u`
  itself (answered from the table of accepted queries) or has `u` as a proper prefix (rejected);
  and a query `u` whose node exists (created by a longer query with prefix `u`) is a proper prefix
  of an accepted query (rejected). Proof: a deterministic representation of the states that drops
  the nodes which are accepted queries (`keepN`), with the invariant "every node has length `j`
  and is a prefix of an accepted query".
* `pfW_rep`: the generic representation lemma for `pfW` (the representation may read the table
  of accepted queries).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.Cascade

open SigabaNeo Cslib
open scoped ENNReal

/-- **State representation for `pfW`**, reading the table of accepted queries. -/
theorem pfW_rep {σ σ' : Type} (p : PrefixFreePRF.Params)
    (inner : List (List Bool) → σ → PMF (List Bool × σ))
    (inner' : List (List Bool) → σ' → PMF (List Bool × σ'))
    (rep : PfTab → σ → σ') (Inv : PfTab × σ → Prop)
    (hpres : ∀ st s xs, Inv (st, s) → Acc p st xs → st.find? (fun e => decide (e.1 = xs)) = none →
      ∀ z ∈ (inner xs s).support, Inv (st ++ [(xs, z.1)], z.2))
    (hstep : ∀ st s xs, Inv (st, s) → Acc p st xs →
      st.find? (fun e => decide (e.1 = xs)) = none →
      (inner xs s).map (fun z => (z.1, rep (st ++ [(xs, z.1)]) z.2)) = inner' xs (rep st s))
    (A : Machine 1) (w0 : List Bool) (st : PfTab) (s : σ) (hs : Inv (st, s)) :
    (A.runWith (pfW p inner) w0 (st, s)).map Prod.fst =
      (A.runWith (pfW p inner') w0 (st, rep st s)).map Prod.fst := by
  have hms := ProbOracleComp.runWith_map_state_of_invariant (pfW p inner) (pfW p inner')
    (fun x => (x.1, rep x.1 x.2)) Inv
    (by
      rintro q ⟨st, s⟩ hx a x' hm
      rcases pfW_support p inner q (st, s) (a, x') hm with h | ⟨xs, hacc, hf, z, hz, hy⟩
      · rw [show x' = (st, s) from h]; exact hx
      · rw [show x' = (st ++ [(xs, z.1)], z.2) from (Prod.mk.inj hy).2]
        exact hpres st s xs hx hacc hf z hz)
    (by
      rintro ⟨o, w⟩ ⟨st, s⟩ hx
      unfold pfW
      simp only
      cases hd : decodeBy PrefixFreePRF.tupleEmb w with
      | none => simp
      | some xs =>
        simp only
        by_cases hacc : Acc p st xs
        · rw [if_pos hacc, if_pos hacc]
          cases hf : List.find? (fun e => decide (e.1 = xs)) st with
          | some e => simp
          | none =>
            simp only [PMF.map_comp, Function.comp_def]
            rw [← hstep st s xs hx hacc hf, PMF.map_comp]
            rfl
        · rw [if_neg hacc, if_neg hacc]
          simp)
    (A.machine.runOracle A.time w0) (st, s) hs
  rw [Machine.runWith, Machine.runWith, ← hms, PMF.map_comp]
  rfl

/-- Dropping the nodes which are accepted queries. -/
def keepN {β : Type} (st : PfTab) (T : NTab β) : NTab β :=
  T.filter fun e => decide (e.1 ∉ st.map Prod.fst)

theorem lookN_filter {β : Type} (P : List (List Bool) → Bool) (T : NTab β) (u : List (List Bool)) :
    lookN (T.filter fun e => P e.1) u = if P u then lookN T u else none := by
  have hcons : ∀ (a : List (List Bool)) (v : β) (T : NTab β), a ≠ u →
      lookN ((a, v) :: T) u = lookN T u := by
    intro a v T ha
    simp [lookN, List.find?, ha]
  have hself : ∀ (v : β) (T : NTab β), lookN ((u, v) :: T) u = some v := by
    intro v T
    simp [lookN, List.find?]
  induction T with
  | nil => simp [lookN]
  | cons e T ih =>
    rcases e with ⟨a, v⟩
    cases hp : P a
    · simp only [List.filter, hp]
      rw [ih]
      by_cases ha : a = u
      · subst ha; simp [hp]
      · rw [hcons a v T ha]
    · simp only [List.filter, hp]
      by_cases ha : a = u
      · subst ha; simp [hp, hself]
      · rw [hcons a v _ ha, hcons a v T ha, ih]

theorem keepN_congr {β : Type} (st st' : PfTab) (T : NTab β)
    (h : ∀ e ∈ T, (e.1 ∈ st.map Prod.fst ↔ e.1 ∈ st'.map Prod.fst)) : keepN st T = keepN st' T := by
  unfold keepN
  apply List.filter_congr
  intro e he
  simp only [decide_eq_decide]
  exact not_congr (h e he)

/-- **Exact queries get fresh answers.** -/
theorem nodeOut_exact (p : PrefixFreePRF.Params) (j : ℕ)
    (ans : (Fin p.outLen → Bool) → List (List Bool) → List Bool)
    (hans : ∀ v xs, xs.length = j → ans v xs = PRF.funWord v) (A : Machine 1) :
    nodeOut p j j (fun _ => Probability.PMF.uniformOfFintype (Fin p.outLen → Bool)) ans A =
      nodeOut p j (j + 1) (fun _ => Probability.PMF.uniformOfFintype (Fin p.outLen → Bool)) ans A := by
  set U := fun _ : ℕ => Probability.PMF.uniformOfFintype (Fin p.outLen → Bool)
  let Inv : PfTab × NTab (Fin p.outLen → Bool) → Prop := fun x =>
    ∀ e ∈ x.2, e.1.length = j ∧ ∃ e' ∈ x.1, e.1 <+: e'.1
  have hmem : ∀ (st : PfTab) xs y (u : List (List Bool)),
      (u ∈ (st ++ [(xs, y)]).map Prod.fst ↔ u ∈ st.map Prod.fst ∨ u = xs) := by
    intro st xs y u; simp [eq_comm]
  have h := pfW_rep p (nodeI p.outLen j j U ans) (nodeI p.outLen j (j + 1) U ans) keepN Inv
    (by
      intro st T xs hI hacc hf z hz
      rcases nodeI_support _ j j U ans xs T z hz with h | ⟨hl, -, v, -, rfl⟩
      · intro e he
        rw [h] at he
        obtain ⟨h1, e', he', h2⟩ := hI e he
        exact ⟨h1, e', List.mem_append_left _ he', h2⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · obtain ⟨h1, e', he', h2⟩ := hI e he
          exact ⟨h1, e', List.mem_append_left _ he', h2⟩
        · rw [List.mem_singleton.mp he]
          exact ⟨by simp; omega, _, List.mem_append_right _ (List.mem_singleton_self _),
            List.take_prefix _ _⟩)
    (by
      intro st T xs hI hacc hf
      have hfresh : ∀ e ∈ st, e.1 ≠ xs := by
        intro e he heq
        rw [List.find?_eq_none] at hf
        exact hf e he (by simp [heq])
      unfold nodeI
      by_cases hl : xs.length < j
      · rw [if_pos hl, if_pos (by omega), PMF.map_comp]
        congr 1
        funext y
        simp only [Function.comp_apply]
        congr 1
        apply keepN_congr
        intro e he
        rw [hmem]
        have : e.1 ≠ xs := fun h' => by have := (hI e he).1; rw [h'] at this; omega
        simp [this]
      · rw [if_neg hl]
        by_cases hj : xs.length = j
        · -- an exact query
          rw [if_pos (by omega)]
          have htake : xs.take j = xs := List.take_of_length_le (by omega)
          have hlk : lookN T xs = none := by
            cases hl' : lookN T xs with
            | none => rfl
            | some v =>
              exfalso
              obtain ⟨-, e', he', hpre⟩ := hI _ (lookN_mem hl')
              by_cases heq : xs = e'.1
              · exact hfresh e' he' heq.symm
              · exact (hacc.2.2 e' he').1 ⟨hpre, heq⟩
          rw [htake, hlk]
          simp only [PMF.map_comp, Function.comp_def, hans _ xs hj]
          have hk : ∀ v : Fin p.outLen → Bool,
              keepN (st ++ [(xs, PRF.funWord v)]) (T ++ [(xs, v)]) = keepN st T := by
            intro v
            unfold keepN
            rw [List.filter_append]
            have h1 : List.filter (fun e => decide (e.1 ∉ (st ++ [(xs, PRF.funWord v)]).map
                Prod.fst)) [(xs, v)] = [] := by simp
            rw [h1, List.append_nil]
            apply List.filter_congr
            intro e he
            simp only [decide_eq_decide]
            rw [hmem]
            have : e.1 ≠ xs := lookN_none hlk e he
            simp [this]
          simp only [hk]
          simp only [uniformWord, BitString.uniformList, PMF.map_comp]
          rfl
        · -- a longer query
          rw [if_neg (by omega)]
          set u := xs.take j
          have hu : u ∉ st.map Prod.fst := by
            intro hu
            obtain ⟨e, he, heq⟩ := List.mem_map.mp hu
            refine (hacc.2.2 e he).2 ⟨?_, ?_⟩
            · rw [heq]; exact List.take_prefix _ _
            · intro h'
              rw [heq] at h'
              have := congrArg List.length h'
              simp [u] at this
              omega
          have hlk : lookN (keepN st T) u = lookN T u := by
            unfold keepN
            rw [lookN_filter (fun a => decide (a ∉ List.map Prod.fst st))]
            simp [hu]
          rw [hlk]
          have hlen : ∀ e ∈ T, e.1 ≠ xs := fun e he h' => by
            have := (hI e he).1; rw [h'] at this; omega
          cases hl' : lookN T u with
          | some v =>
            simp only [PMF.pure_map]
            congr 2
            apply keepN_congr
            intro e he
            rw [hmem]
            simp [hlen e he]
          | none =>
            simp only [PMF.map_comp, Function.comp_def]
            have hlenK : (keepN st T).length = (keepN st T).length := rfl
            simp only [U]
            congr 1
            funext v
            congr 2
            unfold keepN
            rw [List.filter_append]
            congr 1
            · apply List.filter_congr
              intro e he
              simp only [decide_eq_decide]
              rw [hmem]
              simp [hlen e he]
            · have hux : u ≠ xs := by
                intro h'
                have := congrArg List.length h'
                simp [u] at this
                omega
              simp [hmem, hu, hux])
    A (PrefixFreePRF.paramsWord p) [] [] (by intro e he; simp at he)
  unfold nodeOut
  rw [h]
  rfl

end Foundations.Cascade
