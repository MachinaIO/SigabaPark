import Definitions.Def_Foundations_Impl_GGM
import Definitions.Def_Foundations_Impl_PRFMAC
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Transcript
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds

/-!
# The GGM construction (Theorem 4.10): lazily sampled tree levels

Boneh–Shoup (v0.6), proof of Theorem 4.10 (pp. 149–151). The PRG adversary `B'` of the book
answers the PRF queries of `A` with a **lookup table** (its associative array `Map`): the first
time a node `u` of level `ω` is reached, it gets the next value, and later queries through `u`
reuse it. This file studies such table challengers generically.

`lazyO ℓ j ans sel` answers a query `x ∈ {0,1}^ℓ` (other queries get the empty word): with
`u = x[0 .. j)`, if `u` is in the table `T` (a list of pairs `(u, w)`, in order of first
appearance) with value `w`, the answer is `ans w x`; otherwise a value `w ← sel |T|` is drawn (the
law may depend on the number of nodes already in the table: the book's counter `ctr`), `(u, w)` is
appended, and the answer is `ans w x`.

## Main results

* `lazy_eq_eager` (**lazy sampling**): with `sel = uniform {0,1}^m` for every position, the output
  law of `A` is the law against an eager `R ←R Funs[{0,1}^j, {0,1}^m]` (`eagerOut`). Proof:
  `runWith_simulation_of_invariant` (a state simulation, with an invariant, for programs with
  private coins) with the completion of the table (cslib-frontier's `RandomOracle.complete`,
  `RandomOracle.answer_complete`).
* `lazy_seed_pair`: storing a seed `s ←R S` and answering through `G(s)` is storing the pair
  `G(s)` (`f s`) (`runWith_map_state`).
* `lazy_agree` (**the query bound**): two laws `sel`, `sel'` that agree below `N ≥ A.time` give
  the same output law: `A` makes at most `A.time` queries (cslib-frontier's
  `query_bounds_runOracle`), so its table never has more than `A.time` entries (`final_len`).
* `lazy_defer` (**deferred sampling**): drawing `r ← D` before the run and using it as the value of
  the `i`-th new node is the same as drawing it from `D` when that node appears.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.GGM

open SigabaNeo Cslib
open scoped ENNReal

/-! ### Simulation with an invariant, for programs with private coins -/

/-- A probabilistic change of oracle state commuting with the external calls on the states of an
invariant commutes with every program with private coins. -/
theorem runWith_simulation_of_invariant {Query α State State' : Type} {spec : Query → Type}
    (oracle : (q : Query) → StateT State PMF (spec q))
    (oracle' : (q : Query) → StateT State' PMF (spec q)) (relate : State → PMF State')
    (invariant : State → Prop)
    (preserve : ∀ q s, invariant s → ∀ a s', (a, s') ∈ (oracle q s).support → invariant s')
    (step : ∀ q s, invariant s →
      (oracle q s).bind (fun (a, s') => (relate s').map (a, ·)) = (relate s).bind (oracle' q))
    (program : ProbOracleComp spec α) (s : State) (hs : invariant s) :
    (ProbOracleComp.runWith oracle program s).bind (fun (a, s') => (relate s').map (a, ·)) =
      (relate s).bind (ProbOracleComp.runWith oracle' program) := by
  apply OracleComp.run_interpret_simulation_of_invariant _ _ relate invariant ?_ ?_ program s hs
  · intro q state hstate value next hnext
    cases q with
    | inl n =>
      change (value, next) ∈ ((ProbComp.unifOracle n).map (·, state)).support at hnext
      obtain ⟨_, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hnext
      exact (Prod.mk.inj heq).2 ▸ hstate
    | inr q => exact preserve q state hstate value next hnext
  · intro q state hstate
    cases q with
    | inl n =>
      change ((ProbComp.unifOracle n).map (·, state)).bind
        (fun (a, next) => (relate next).map (a, ·)) =
          (relate state).bind (fun next => (ProbComp.unifOracle n).map (·, next))
      simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      exact PMF.bind_comm _ _ _
    | inr q => exact step q state hstate

/-- Forgetting the related state. -/
theorem map_fst_bind_relate {α σ σ' : Type} (μ : PMF (α × σ)) (relate : σ → PMF σ') :
    (μ.bind (fun (a, s') => (relate s').map (a, ·))).map Prod.fst = μ.map Prod.fst := by
  rw [PMF.map_bind]
  rw [show (fun x : α × σ => ((match x with | (a, s') => (relate s').map (a, ·)) :
      PMF (α × σ')).map Prod.fst) = fun x => PMF.pure x.1 from by
    funext x
    rcases x with ⟨a, s'⟩
    simp only [PMF.map_comp]
    exact PMF.map_const _ _]
  exact PMF.bind_pure_comp _ _

/-! ### Tables -/

/-- A lookup table: pairs `(node, value)` in order of first appearance. -/
abbrev Table := List (List Bool × List Bool)

/-- The value of the node `u` in the table, if any. -/
def look (T : Table) (u : List Bool) : Option (List Bool) :=
  (T.find? fun e => decide (e.1 = u)).map Prod.snd

theorem look_nil (u : List Bool) : look [] u = none := rfl

theorem look_append (T : Table) (e : List Bool × List Bool) (u : List Bool) :
    look (T ++ [e]) u = match look T u with
      | some w => some w
      | none => if e.1 = u then some e.2 else none := by
  unfold look
  rw [List.find?_append]
  cases h : T.find? (fun e => decide (e.1 = u)) with
  | some e' => rfl
  | none =>
    simp only [Option.none_or, Option.map_none]
    by_cases he : e.1 = u
    · simp [List.find?, he]
    · simp [List.find?, he]

theorem look_append_self (T : Table) (u w : List Bool) (h : look T u = none) :
    look (T ++ [(u, w)]) u = some w := by
  rw [look_append, h]
  simp

theorem look_append_ne (T : Table) (u u' w : List Bool) (hne : u ≠ u') :
    look (T ++ [(u, w)]) u' = look T u' := by
  rw [look_append]
  cases look T u' with
  | some w' => rfl
  | none => simp [hne]

theorem look_mem {T : Table} {u w : List Bool} (h : look T u = some w) : (u, w) ∈ T := by
  unfold look at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.mem_of_find?_eq_some he
  have h2 := List.find?_some he
  simp only [decide_eq_true_eq] at h2
  rw [← h2]
  exact h1

theorem look_map (T : Table) (g : List Bool → List Bool) (u : List Bool) :
    look (T.map fun e => (e.1, g e.2)) u = (look T u).map g := by
  unfold look
  rw [List.find?_map]
  simp only [Function.comp_def]
  cases T.find? (fun e => decide (e.1 = u)) <;> rfl

/-! ### The lazy challenger -/

/-- **The lazy challenger** at level `j` with the answer `ans` and the value laws `sel`. -/
noncomputable def lazyO (ell j : ℕ) (ans : List Bool → List Bool → List Bool)
    (sel : ℕ → PMF (List Bool)) : Fin 1 × List Bool → StateT Table PMF (List Bool) := fun q T =>
  if q.2.length = ell then
    match look T (q.2.take j) with
    | some w => PMF.pure (ans w q.2, T)
    | none => (sel T.length).map fun w => (ans w q.2, T ++ [(q.2.take j, w)])
  else PMF.pure ([], T)

/-- The output law of `A` against the lazy challenger, from the empty table. -/
noncomputable def lazyOut (ell j : ℕ) (ans : List Bool → List Bool → List Bool)
    (sel : ℕ → PMF (List Bool)) (A : Machine 1) (w0 : List Bool) : PMF (List Bool) :=
  (A.runWith (lazyO ell j ans sel) w0 []).map Prod.fst

theorem lazyO_support (ell j : ℕ) (ans : List Bool → List Bool → List Bool)
    (sel : ℕ → PMF (List Bool)) (q : Fin 1 × List Bool) (T : Table) :
    ∀ y ∈ (lazyO ell j ans sel q T).support,
      y.2 = T ∨ ∃ w ∈ (sel T.length).support, y.2 = T ++ [(q.2.take j, w)] := by
  intro y hy
  unfold lazyO at hy
  split_ifs at hy
  · split at hy
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hy
      exact Or.inl (by rw [hy])
    · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact Or.inr ⟨w, hw, rfl⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hy
    exact Or.inl (by rw [hy])

/-! ### Lazy sampling: the lazy challenger is an eager random function -/

section LazyEager

variable (ell j m : ℕ) (ans : List Bool → List Bool → List Bool)

/-- The cache of the table, on the typed nodes `Fin j → Bool`. -/
def cacheOf (T : Table) : RandomOracle.Cache (fun _ : (Fin j → Bool) => (Fin m → Bool)) :=
  fun v => (look T (PRF.funWord v)).map (PRF.wordFun m)

/-- The eager challenger with its table as state. -/
noncomputable def eagerO : Fin 1 × List Bool → StateT (PRF.Funs j m) PMF (List Bool) :=
  fun q R => (PRF.evalOracle ell (eagerG j m ans R) q ()).map fun y => (y.1, R)

/-- The law of the values: uniform. -/
noncomputable def dist : (v : Fin j → Bool) → PMF (Fin m → Bool) :=
  fun _ => Probability.PMF.uniformOfFintype (Fin m → Bool)

theorem cacheOf_nil : cacheOf j m [] = fun _ => none := by
  funext v; rfl

theorem funWord_inj {k : ℕ} {a b : Fin k → Bool} (h : PRF.funWord a = PRF.funWord b) : a = b := by
  rw [← PRF.wordFun_funWord a, ← PRF.wordFun_funWord b, h]

theorem cacheOf_append (T : Table) (v : Fin j → Bool) (val : Fin m → Bool)
    (h : look T (PRF.funWord v) = none) :
    cacheOf j m (T ++ [(PRF.funWord v, PRF.funWord val)]) =
      Function.update (cacheOf j m T) v (some val) := by
  funext v'
  by_cases hv : v' = v
  · subst hv
    simp [cacheOf, look_append_self _ _ _ h, PRF.wordFun_funWord]
  · rw [Function.update_of_ne hv]
    unfold cacheOf
    rw [look_append_ne _ _ _ _ (fun h' => hv (funWord_inj h').symm)]

theorem answer_step {β : Type} (c : RandomOracle.Cache (fun _ : (Fin j → Bool) => (Fin m → Bool)))
    (v : Fin j → Bool) (hc : c v = none) (g : (Fin m → Bool) → PRF.Funs j m → β) :
    ((Probability.PMF.uniformOfFintype (Fin m → Bool)).bind fun val =>
      (RandomOracle.complete (dist j m) (Function.update c v (some val))).map (g val)) =
      (RandomOracle.complete (dist j m) c).map fun R => g (R v) R := by
  have hac := RandomOracle.answer_complete (dist j m) c v
  rw [RandomOracle.answer_of_none _ _ _ hc] at hac
  have h2 := congrArg (PMF.map fun z : (Fin m → Bool) × PRF.Funs j m => g z.1 z.2) hac
  simp only [Probability.PMF.monad_bind_eq_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp] at h2
  rw [show (fun z : (Fin m → Bool) × PRF.Funs j m => g z.1 z.2) ∘ (fun table => (table v, table)) =
    fun R => g (R v) R from rfl] at h2
  refine Eq.trans ?_ h2
  simp only [dist]
  congr 1
  funext val
  simp only [Function.comp_apply, PMF.map_comp]
  rfl

/-- **Lazy sampling.** With uniform values of `m` bits at every position, the lazy challenger at
level `j ≤ ℓ` gives `A` the output law of the eager challenger of `R ←R Funs[{0,1}^j, {0,1}^m]`. -/
theorem lazy_eq_eager (hj : j ≤ ell) (A : Machine 1) (w0 : List Bool) :
    lazyOut ell j ans (fun _ => uniformWord m) A w0 = eagerOut ell j m ans A w0 := by
  let relate : Table → PMF (PRF.Funs j m) := fun T => RandomOracle.complete (dist j m) (cacheOf j m T)
  let Inv : Table → Prop := fun T => ∀ e ∈ T, e.2.length = m
  have hpres : ∀ q T, Inv T → ∀ a T', (a, T') ∈ (lazyO ell j ans (fun _ => uniformWord m) q T).support →
      Inv T' := by
    intro q T hT a T' hy
    rcases lazyO_support ell j ans _ q T (a, T') hy with h | ⟨w, hw, h⟩
    · rw [show T' = T from h]; exact hT
    · rw [show T' = T ++ [(q.2.take j, w)] from h]
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hT e he
      · rw [List.mem_singleton.mp he]
        exact BitString.length_of_mem_support_uniformList hw
  have hstep : ∀ q T, Inv T →
      (lazyO ell j ans (fun _ => uniformWord m) q T).bind (fun (a, s') => (relate s').map (a, ·)) =
        (relate T).bind (eagerO ell j m ans q) := by
    rintro ⟨o, x⟩ T hT
    unfold lazyO eagerO
    simp only
    by_cases hx : x.length = ell
    · rw [if_pos hx]
      set u := x.take j with hu
      have hul : u.length = j := by rw [hu, List.length_take]; omega
      set v := PRF.wordFun j u
      have hv : PRF.funWord v = u := by
        have h0 := PRF.funWord_wordFun u
        rw [hul] at h0
        exact h0
      have heag : ∀ R : PRF.Funs j m, (PRF.evalOracle ell (eagerG j m ans R) (o, x) ()).map
          (fun y => (y.1, R)) = PMF.pure (ans (PRF.funWord (R v)) x, R) := by
        intro R
        simp [PRF.evalOracle, hx, eagerG, ← hu, v]
      simp only [heag]
      cases hl : look T u with
      | some w =>
        simp only [PMF.pure_bind]
        have hw : w.length = m := hT _ (look_mem hl)
        have hc : cacheOf j m T v = some (PRF.wordFun m w) := by
          simp [cacheOf, hv, hl]
        rw [← PMF.bind_pure_comp]
        apply Probability.PMF.bind_congr_on_support
        intro R hR
        rw [RandomOracle.complete_agrees (dist j m) _ R hR v _ hc]
        rw [show PRF.funWord (PRF.wordFun m w) = w from by
          rw [← hw]; exact PRF.funWord_wordFun w]
        rfl
      | none =>
        have hc : cacheOf j m T v = none := by simp [cacheOf, hv, hl]
        have hac := answer_step j m (cacheOf j m T) v hc
          (fun val R => (ans (PRF.funWord val) x, R))
        rw [PMF.bind_map]
        change (BitString.uniformList m).bind _ = _
        rw [BitString.uniformList, PMF.bind_map]
        rw [← PMF.bind_pure_comp] at hac
        refine Eq.trans ?_ hac
        congr 1
        funext val
        simp only [Function.comp_apply]
        change PMF.map _ (RandomOracle.complete (dist j m)
          (cacheOf j m (T ++ [(u, PRF.funWord val)]))) = _
        rw [← hv, cacheOf_append j m T v val (by rw [hv]; exact hl)]
        rfl
    · rw [if_neg hx]
      simp only [PMF.pure_bind]
      rw [← PMF.bind_pure_comp]
      congr 1
      funext R
      simp [PRF.evalOracle, hx]
  have hsim := runWith_simulation_of_invariant (lazyO ell j ans (fun _ => uniformWord m))
    (eagerO ell j m ans) relate Inv hpres hstep (A.machine.runOracle A.time w0) []
    (by intro e he; simp at he)
  have h1 := congrArg (PMF.map Prod.fst) hsim
  rw [map_fst_bind_relate] at h1
  unfold lazyOut
  rw [Machine.runWith, h1, eagerOut]
  have hrel : relate [] = Probability.PMF.uniformOfFintype (PRF.Funs j m) := by
    simp only [relate, cacheOf_nil, RandomOracle.complete_empty, dist]
    exact Probability.PMF.pi_uniformOfFintype
  rw [hrel, PMF.map_bind]
  congr 1
  funext R
  have hms := ProbOracleComp.runWith_map_state (PRF.evalOracle ell (eagerG j m ans R))
    (eagerO ell j m ans) (fun _ => R) (fun q s => by rfl) (A.machine.runOracle A.time w0) ()
  rw [← hms, PMF.map_comp]
  rfl

end LazyEager

/-! ### Seeds and pairs -/

section SeedPair

variable (n : ℕ) (f : List Bool → List Bool) (ell j : ℕ)

theorem ansP_f (hj : j < ell) (s x : List Bool) (hx : x.length = ell) :
    ansP n f j (f s) x = ansS n f j s x := by
  unfold ansP ansS
  rw [show x.drop j = x[j]'(by omega) :: x.drop (j + 1) from List.drop_eq_getElem_cons (by omega),
    List.getD_eq_getElem _ _ (by omega)]
  rfl

/-- **Seeds and pairs.** Storing a seed `s ←R {0,1}^n` and answering through `f(s)` is storing
the pair `f(s)`. -/
theorem lazy_seed_pair (hj : j < ell) (A : Machine 1) (w0 : List Bool) :
    lazyOut ell j (ansP n f j) (fun _ => (uniformWord n).map f) A w0 =
      lazyOut ell j (ansS n f j) (fun _ => uniformWord n) A w0 := by
  let rep : Table → Table := fun T => T.map fun e => (e.1, f e.2)
  have hms := ProbOracleComp.runWith_map_state (lazyO ell j (ansS n f j) (fun _ => uniformWord n))
    (lazyO ell j (ansP n f j) (fun _ => (uniformWord n).map f)) rep (by
      rintro ⟨o, x⟩ T
      unfold lazyO
      simp only
      by_cases hx : x.length = ell
      · rw [if_pos hx, if_pos hx]
        show _ = match look (T.map fun e => (e.1, f e.2)) (x.take j) with
          | some w => _ | none => _
        rw [look_map]
        cases look T (x.take j) with
        | some s =>
          simp only [Option.map_some, PMF.pure_map]
          rw [ansP_f n f ell j hj s x hx]
        | none =>
          simp only [Option.map_none, PMF.map_comp]
          congr 1
          funext s
          simp [rep, ansP_f n f ell j hj s x hx]
      · rw [if_neg hx, if_neg hx, PMF.pure_map])
    (A.machine.runOracle A.time w0) []
  unfold lazyOut
  rw [Machine.runWith, Machine.runWith, ← show rep [] = [] from rfl, ← hms, PMF.map_comp]
  rfl

end SeedPair

/-! ### The query bound -/

section QueryBound

variable (ell j : ℕ) (ans : List Bool → List Bool → List Bool)

/-- **The table never has more entries than `A`'s clock.** -/
theorem final_len (sel : ℕ → PMF (List Bool)) (A : Machine 1) (w0 : List Bool) :
    ∀ x ∈ (A.runWith (lazyO ell j ans sel) w0 []).support, x.2.length ≤ A.time := by
  intro x hx
  rw [Machine.runWith, ← ProbOracleComp.run_interpret_withTranscript _ _ [] []] at hx
  obtain ⟨⟨r, T, tr⟩, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  have hinv := ProbOracleComp.runWith_invariant
    (OracleComp.withTranscript (lazyO ell j ans sel))
    (fun st => st.1.length ≤ st.2.length) (by
      rintro q ⟨T₀, tr₀⟩ hT₀ a ⟨T₁, tr₁⟩ hmem
      simp only [OracleComp.withTranscript] at hmem
      obtain ⟨⟨a', T'⟩, hT', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      simp only [Prod.mk.injEq] at heq
      obtain ⟨-, rfl, rfl⟩ := heq
      simp only [List.length_cons]
      rcases lazyO_support ell j ans sel q T₀ _ hT' with h | ⟨w, -, h⟩
      · simp only at h; rw [h]; simp only at hT₀; omega
      · simp only at h; rw [h, List.length_append]; simp only at hT₀; simp; omega)
    (A.machine.runOracle A.time w0) ([], []) (by simp) r (T, tr) hy
  have hq := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time w0).1
  have htr := hq.length_transcript_le (lazyO ell j ans sel) hy
  simp only at hinv ⊢
  omega

/-- **The query bound**: value laws that agree below `N ≥ A.time` give the same output law. -/
theorem lazy_agree (sel sel' : ℕ → PMF (List Bool)) (N : ℕ) (hsel : ∀ c < N, sel c = sel' c)
    (A : Machine 1) (hN : A.time ≤ N) (w0 : List Bool) :
    lazyOut ell j ans sel A w0 = lazyOut ell j ans sel' A w0 := by
  let G : Table → Prop := fun T => T.length ≤ N
  have hbad : ∀ s : ℕ → PMF (List Bool), ∀ q T, ¬ G T →
      ∀ y ∈ (lazyO ell j ans s q T).support, ¬ G y.2 := by
    intro s q T hT y hy
    rcases lazyO_support ell j ans s q T y hy with h | ⟨w, -, h⟩
    · rw [h]; exact hT
    · rw [h]; simp only [G, List.length_append, List.length_singleton] at hT ⊢; omega
  have hag : ∀ q T, G T → ∀ y, G y.2 → lazyO ell j ans sel q T y = lazyO ell j ans sel' q T y := by
    rintro ⟨o, x⟩ T hT y hy
    unfold lazyO
    simp only
    split_ifs with hx
    · cases look T (x.take j) with
      | some w => rfl
      | none =>
        by_cases hlt : T.length < N
        · simp only; rw [hsel _ hlt]
        · have hz : ∀ s : ℕ → PMF (List Bool),
              ((s T.length).map fun w => (ans w x, T ++ [(x.take j, w)])) y = 0 := by
            intro s
            refine (PMF.apply_eq_zero_iff _ _).mpr fun hm => ?_
            obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
            simp only [G, List.length_append, List.length_singleton] at hy
            omega
          simp only
          rw [hz sel, hz sel']
    · rfl
  have hrun := PRFMAC.runWith_agree (lazyO ell j ans sel) (lazyO ell j ans sel') G
    (hbad sel) (hbad sel') hag (A.machine.runOracle A.time w0) []
  have heq : A.runWith (lazyO ell j ans sel) w0 [] = A.runWith (lazyO ell j ans sel') w0 [] := by
    ext x
    by_cases hx : G x.2
    · exact hrun x hx
    · have h1 : A.runWith (lazyO ell j ans sel) w0 [] x = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hm => hx ((final_len ell j ans sel A w0 x hm).trans hN)
      have h2 : A.runWith (lazyO ell j ans sel') w0 [] x = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hm => hx ((final_len ell j ans sel' A w0 x hm).trans hN)
      rw [h1, h2]
  unfold lazyOut
  rw [heq]

end QueryBound

/-! ### Deferred sampling -/

section Defer

variable (ell j : ℕ) (ans : List Bool → List Bool → List Bool) (base : ℕ → PMF (List Bool))
  (i : ℕ)

/-- The value laws with the fixed value `r` at position `i`. -/
noncomputable def selAt (r : PMF (List Bool)) : ℕ → PMF (List Bool) :=
  fun c => if c = i then r else base c

/-- The lazy challenger carrying the value `r` of position `i` in its state. -/
noncomputable def carryO : Fin 1 × List Bool → StateT (Table × List Bool) PMF (List Bool) :=
  fun q s => (lazyO ell j ans (selAt base i (PMF.pure s.2)) q s.1).map fun y => (y.1, (y.2, s.2))

/-- The relation: before position `i` is used, the value is still to be drawn from `D`; after,
it is the value stored at position `i`. -/
noncomputable def relD (D : PMF (List Bool)) (T : Table) : PMF (Table × List Bool) :=
  if T.length ≤ i then D.map fun r => (T, r) else PMF.pure (T, (T.getD i ([], [])).2)

theorem relD_fst (D : PMF (List Bool)) (T : Table) : ∀ s ∈ (relD i D T).support, s.1 = T := by
  intro s hs
  unfold relD at hs
  split_ifs at hs
  · obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs; rfl
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hs; rw [hs]

/-- **Deferred sampling.** Drawing `r ← D` before the run and giving the `i`-th new node the value
`r` is drawing its value from `D` when the node appears. -/
theorem lazy_defer (D : PMF (List Bool)) (A : Machine 1) (w0 : List Bool) :
    D.bind (fun r => lazyOut ell j ans (selAt base i (PMF.pure r)) A w0) =
      lazyOut ell j ans (selAt base i D) A w0 := by
  have hstep : ∀ q T, (lazyO ell j ans (selAt base i D) q T).bind
      (fun (a, s') => (relD i D s').map (a, ·)) = (relD i D T).bind (carryO ell j ans base i q) := by
    rintro ⟨o, x⟩ T
    have hcarry : ∀ s ∈ (relD i D T).support, carryO ell j ans base i (o, x) s =
        (lazyO ell j ans (selAt base i (PMF.pure s.2)) (o, x) T).map fun y => (y.1, (y.2, s.2)) := by
      intro s hs
      rw [carryO, relD_fst i D T s hs]
    rw [Probability.PMF.bind_congr_on_support _ _ _ hcarry]
    unfold lazyO
    simp only
    by_cases hx : x.length = ell
    · simp only [if_pos hx]
      cases hl : look T (x.take j) with
      | some w =>
        simp only [PMF.pure_bind, PMF.pure_map]
        rw [← PMF.bind_pure_comp]
        apply Probability.PMF.bind_congr_on_support
        rintro ⟨s1, s2⟩ hs
        have := relD_fst i D T _ hs
        simp only at this
        subst this
        rfl
      | none =>
        simp only [PMF.bind_map, PMF.map_comp]
        rcases lt_trichotomy T.length i with hlt | heq | hgt
        · -- before position `i`
          have hrel : ∀ w, relD i D (T ++ [(x.take j, w)]) =
              D.map fun r => (T ++ [(x.take j, w)], r) := by
            intro w; unfold relD; rw [if_pos (by simp; omega)]
          have hsel : ∀ r : PMF (List Bool), selAt base i r T.length = base T.length := by
            intro r; unfold selAt; rw [if_neg (by omega)]
          simp only [Function.comp_def, hrel, hsel, PMF.map_comp]
          unfold relD
          rw [if_pos hlt.le, PMF.bind_map]
          simp only [Function.comp_def, hsel]
          simp only [← PMF.bind_pure_comp, Function.comp_def]
          exact PMF.bind_comm _ _ _
        · -- at position `i`
          have hrel : ∀ w, relD i D (T ++ [(x.take j, w)]) =
              PMF.pure (T ++ [(x.take j, w)], w) := by
            intro w
            unfold relD
            rw [if_neg (by simp; omega)]
            congr
            rw [← heq, List.getD_eq_getElem _ _ (by simp)]
            simp
          have hsel : ∀ r : PMF (List Bool), selAt base i r T.length = r := by
            intro r; unfold selAt; rw [if_pos heq]
          simp only [Function.comp_def, hrel, hsel, PMF.pure_map]
          unfold relD
          rw [if_pos heq.le, PMF.bind_map]
          simp only [Function.comp_def, hsel, PMF.pure_map]
        · -- after position `i`
          have hrel : ∀ w, relD i D (T ++ [(x.take j, w)]) =
              PMF.pure (T ++ [(x.take j, w)], (T.getD i ([], [])).2) := by
            intro w
            unfold relD
            rw [if_neg (by simp; omega)]
            congr 2
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hgt,
              List.getElem_append_left]
          have hsel : ∀ r : PMF (List Bool), selAt base i r T.length = base T.length := by
            intro r; unfold selAt; rw [if_neg (by omega)]
          simp only [Function.comp_def, hrel, hsel, PMF.pure_map]
          unfold relD
          rw [if_neg (by omega), PMF.pure_bind]
          simp only [hsel, PMF.map_comp, Function.comp_def]
          exact PMF.bind_pure_comp _ _
    · simp only [if_neg hx, PMF.pure_bind, PMF.pure_map]
      rw [← PMF.bind_pure_comp]
      apply Probability.PMF.bind_congr_on_support
      rintro ⟨s1, s2⟩ hs
      have := relD_fst i D T _ hs
      simp only at this
      subst this
      rfl
  have hsim := ProbOracleComp.runWith_simulation (lazyO ell j ans (selAt base i D))
    (carryO ell j ans base i) (relD i D) hstep (A.machine.runOracle A.time w0) []
  have h1 := congrArg (PMF.map Prod.fst) hsim
  rw [map_fst_bind_relate] at h1
  unfold lazyOut
  rw [Machine.runWith, h1]
  unfold relD
  rw [if_pos (by simp : ([] : Table).length ≤ i), PMF.bind_map, PMF.map_bind]
  congr 1
  funext r
  simp only [Function.comp_apply]
  have hms := ProbOracleComp.runWith_map_state_of_invariant (carryO ell j ans base i)
    (lazyO ell j ans (selAt base i (PMF.pure r))) Prod.fst (fun s => s.2 = r)
    (by
      rintro q ⟨T, r'⟩ hs a ⟨T', r''⟩ hm
      unfold carryO at hm
      obtain ⟨y, -, hy⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      simp only [Prod.mk.injEq] at hy
      simp only at hs ⊢
      rw [← hy.2.2, hs])
    (by
      rintro q ⟨T, r'⟩ hs
      simp only at hs
      subst hs
      unfold carryO
      rw [PMF.map_comp]
      exact PMF.map_id _)
    (A.machine.runOracle A.time w0) ([], r) rfl
  rw [Machine.runWith, ← hms, PMF.map_comp]
  rfl

end Defer

end Foundations.GGM
