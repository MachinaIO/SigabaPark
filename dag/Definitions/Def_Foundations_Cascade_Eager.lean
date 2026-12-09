import Definitions.Def_Foundations_Cascade_Steps

/-!
# The cascade (Theorem 6.4): lazily sampled nodes are eager random functions

Boneh–Shoup (v0.6), proof of Theorem 6.4 (p. 229). The node challengers of
`Def_Foundations_Cascade_Node` sample their nodes lazily. Here:

* `nodeOut_eq_eager` (**lazy sampling**): with uniform values in a finite type `β`, the node
  challenger at node length `m ≤ t` gives `A` the output law of the prefix-free challenger
  `pfOracle p (eagerG …)` answering through an eager `R ←R Funs[X^m, β]`
  (`R` is a function on `Fin m → Fin n → Bool`, the typed nodes; `nd` reads a node as such).
  Proof: `pfW_sim` with the completion of the table (cslib-frontier's `RandomOracle.complete`).
* `pfW_unit`: the challenger `pfW` with an inner sampler that keeps a fixed private state is the
  prefix-free challenger `pfOracle` of the book.
* `pfOracle_congr`: `pfOracle p g` reads `g` only on `X^{≤ℓ}`.
* `eagerOut_snoc` (**one more level**): `Funs[X^j, Funs[X, β]] ≃ Funs[X^{j+1}, β]`, so storing a
  uniform function `X → β` at every node of length `j` is storing a uniform value at every node of
  length `j + 1`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.Cascade

open SigabaNeo Cslib
open scoped ENNReal

/-! ### Typed nodes -/

/-- A sequence of blocks read as a typed node `Fin m → Fin n → Bool` (missing bits read `false`). -/
def nd (m n : ℕ) (u : List (List Bool)) : Fin m → Fin n → Bool :=
  fun i b => (u.getD i []).getD b false

/-- The sequence of blocks of a typed node. -/
def un {m n : ℕ} (d : Fin m → Fin n → Bool) : List (List Bool) :=
  List.ofFn fun i => List.ofFn (d i)

theorem nd_un {m n : ℕ} (d : Fin m → Fin n → Bool) : nd m n (un d) = d := by
  funext i b
  simp [nd, un, List.getD_eq_getElem?_getD]

theorem un_nd (m n : ℕ) (u : List (List Bool)) (hu : u.length = m) (hb : ∀ a ∈ u, a.length = n) :
    un (nd m n u) = u := by
  apply List.ext_getElem (by simp [un, hu])
  intro i h1 h2
  simp only [un, List.getElem_ofFn]
  have hl : (u[i]).length = n := hb _ (List.getElem_mem _)
  apply List.ext_getElem (by simp [hl])
  intro b h3 h4
  simp [nd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h4]

/-! ### The prefix-free challenger as a `pfW` -/

theorem pfW_unit {σ : Type} (p : PrefixFreePRF.Params)
    (g : σ → List (List Bool) → PMF (List Bool))
    (A : Machine 1) (w0 : List Bool) (st : PfTab) (s0 : σ) :
    (A.runWith (pfW p (fun xs s => (g s xs).map fun y => (y, s))) w0 (st, s0)).map Prod.fst =
      (A.runWith (PrefixFreePRF.pfOracle p (g s0)) w0 st).map Prod.fst := by
  have hms := ProbOracleComp.runWith_map_state_of_invariant
    (pfW p (fun xs s => (g s xs).map fun y => (y, s)))
    (PrefixFreePRF.pfOracle p (g s0)) (fun x => x.1) (fun x => x.2 = s0)
    (by
      intro q x hx a x' hm
      rcases pfW_support p _ q x (a, x') hm with h | ⟨xs, -, -, z, hz, hy⟩
      · rw [show x' = x from h]; exact hx
      · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
        rw [show x' = _ from (Prod.mk.inj hy).2]; exact hx)
    (by
      rintro ⟨o, w⟩ ⟨st, s⟩ hs
      simp only at hs
      subst hs
      unfold pfW PrefixFreePRF.pfOracle
      simp only
      cases hd : decodeBy PrefixFreePRF.tupleEmb w with
      | none => simp
      | some xs =>
        simp only
        by_cases hacc : Acc p st xs
        · have hacc' : xs ≠ [] ∧ PrefixFreePRF.IsInput p xs ∧
              ∀ e ∈ st, ¬ PrefixFreePRF.ProperPrefix xs e.1 ∧ ¬ PrefixFreePRF.ProperPrefix e.1 xs :=
            hacc
          rw [if_pos hacc, if_pos hacc']
          cases hf : List.find? (fun e => decide (e.1 = xs)) st with
          | some e => simp
          | none => simp [PMF.map_comp, Function.comp_def]
        · have hacc' : ¬ (xs ≠ [] ∧ PrefixFreePRF.IsInput p xs ∧
              ∀ e ∈ st, ¬ PrefixFreePRF.ProperPrefix xs e.1 ∧
                ¬ PrefixFreePRF.ProperPrefix e.1 xs) := hacc
          rw [if_neg hacc, if_neg hacc']
          simp)
    (A.machine.runOracle A.time w0) (st, s0) rfl
  rw [Machine.runWith, Machine.runWith, ← hms, PMF.map_comp]
  rfl

/-- `pfOracle p g` reads `g` only on `X^{≤ℓ}`. -/
theorem pfOracle_congr (p : PrefixFreePRF.Params) {g g' : List (List Bool) → PMF (List Bool)}
    (h : ∀ xs, PrefixFreePRF.IsInput p xs → g xs = g' xs) :
    PrefixFreePRF.pfOracle p g = PrefixFreePRF.pfOracle p g' := by
  funext q st
  unfold PrefixFreePRF.pfOracle
  split
  · split_ifs with hx
    · split
      · rfl
      · rw [h _ hx.2.1]
    · rfl
  · rfl

/-! ### Lazy sampling -/

section LazyEager

variable {β : Type} [Fintype β] [Nonempty β] (kappa m n t : ℕ)
  (ans : β → List (List Bool) → List Bool)

/-- The eager answers of a function `R ∈ Funs[X^m, β]`. -/
noncomputable def eagerG (R : (Fin m → Fin n → Bool) → β) : List (List Bool) → PMF (List Bool) :=
  fun xs => if xs.length < t then uniformWord kappa else PMF.pure (ans (R (nd m n (xs.take m))) xs)

/-- The output law of `A` against the eager challenger of `R ←R Funs[X^m, β]`. -/
noncomputable def eagerOut (p : PrefixFreePRF.Params) (m t : ℕ)
    (ans : β → List (List Bool) → List Bool) (A : Machine 1) : PMF (List Bool) :=
  (Probability.PMF.uniformOfFintype ((Fin m → Fin p.blockLen → Bool) → β)).bind fun R =>
    (A.runWith (PrefixFreePRF.pfOracle p (eagerG p.outLen m p.blockLen t ans R))
      (PrefixFreePRF.paramsWord p) []).map Prod.fst

/-- The cache of a node table. -/
def cacheOf (T : NTab β) : RandomOracle.Cache (fun _ : (Fin m → Fin n → Bool) => β) :=
  fun d => lookN T (un d)

/-- The law of the values. -/
noncomputable def distU : (d : Fin m → Fin n → Bool) → PMF β :=
  fun _ => Probability.PMF.uniformOfFintype β

theorem cacheOf_append (T : NTab β) (u : List (List Bool)) (v : β)
    (hu : u.length = m) (hb : ∀ a ∈ u, a.length = n) (h : lookN T u = none) :
    cacheOf m n (T ++ [(u, v)]) = Function.update (cacheOf m n T) (nd m n u) (some v) := by
  funext d
  by_cases hd : d = nd m n u
  · subst hd
    simp only [cacheOf, Function.update_self, un_nd m n u hu hb, lookN_append, h]
    simp
  · rw [Function.update_of_ne hd]
    unfold cacheOf
    rw [lookN_append]
    cases lookN T (un d) with
    | some w => rfl
    | none =>
      have : u ≠ un d := fun he => hd (by rw [he, nd_un])
      simp [this]

theorem answer_step' {γ : Type} (c : RandomOracle.Cache (fun _ : (Fin m → Fin n → Bool) => β))
    (d : Fin m → Fin n → Bool) (hc : c d = none) (g : β → ((Fin m → Fin n → Bool) → β) → γ) :
    ((Probability.PMF.uniformOfFintype β).bind fun v =>
      (RandomOracle.complete (distU m n) (Function.update c d (some v))).map (g v)) =
      (RandomOracle.complete (distU m n) c).map fun R => g (R d) R := by
  have hac := RandomOracle.answer_complete (distU (β := β) m n) c d
  rw [RandomOracle.answer_of_none _ _ _ hc] at hac
  have h2 := congrArg (PMF.map fun z : β × ((Fin m → Fin n → Bool) → β) => g z.1 z.2) hac
  simp only [Probability.PMF.monad_bind_eq_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp] at h2
  rw [show (fun z : β × ((Fin m → Fin n → Bool) → β) => g z.1 z.2) ∘ (fun table => (table d, table)) =
    fun R => g (R d) R from rfl] at h2
  refine Eq.trans ?_ h2
  simp only [distU]
  congr 1
  funext val
  simp only [Function.comp_apply, PMF.map_comp]
  rfl

/-- The completion of the cache of a node table. -/
noncomputable def relC (T : NTab β) : PMF ((Fin m → Fin n → Bool) → β) :=
  RandomOracle.complete (distU m n) (cacheOf m n T)

/-- **Lazy sampling.** -/
theorem nodeOut_eq_eager (p : PrefixFreePRF.Params) (hm : m ≤ t) (A : Machine 1) :
    nodeOut p m t (fun _ => Probability.PMF.uniformOfFintype β) ans A = eagerOut p m t ans A := by
  have h := pfW_sim p (nodeI p.outLen m t (fun _ => Probability.PMF.uniformOfFintype β) ans)
    (fun xs R => (eagerG p.outLen m p.blockLen t ans R xs).map fun y => (y, R)) (relC m p.blockLen)
    (fun _ => True)
    (by intros; trivial) (by
      intro st T xs _ hacc _
      unfold nodeI eagerG
      by_cases hl : xs.length < t
      · simp only [if_pos hl, PMF.bind_map]
        simp only [Function.comp_def]
        have hc := PMF.bind_comm (uniformWord p.outLen) (relC m p.blockLen T)
          (fun y x => PMF.pure (y, x))
        simp only [← PMF.bind_pure_comp]
        exact hc
      · simp only [if_neg hl, PMF.pure_map]
        set u := xs.take m
        have hu : u.length = m := by simp [u]; omega
        have hb : ∀ a ∈ u, a.length = p.blockLen := fun a ha => hacc.2.1.2 a (List.mem_of_mem_take ha)
        have hun : un (nd m p.blockLen u) = u := un_nd m p.blockLen u hu hb
        cases hlk : lookN T u with
        | some v =>
          simp only [PMF.pure_bind]
          rw [← PMF.bind_pure_comp]
          apply Probability.PMF.bind_congr_on_support
          intro R hR
          rw [RandomOracle.complete_agrees (distU m p.blockLen) _ R hR (nd m p.blockLen u) v
            (by simp [cacheOf, hun, hlk])]
          simp only [Function.comp_apply, PMF.pure_map]
        | none =>
          have hc : cacheOf m p.blockLen T (nd m p.blockLen u) = none := by simp [cacheOf, hun, hlk]
          have hac := answer_step' m p.blockLen (cacheOf m p.blockLen T) (nd m p.blockLen u) hc (fun v R => (ans v xs, R))
          rw [PMF.bind_map]
          simp only [Function.comp_def]
          rw [show (fun v => (relC m p.blockLen (T ++ [(u, v)])).map (fun x => (ans v xs, x))) =
              fun v => (RandomOracle.complete (distU m p.blockLen)
                (Function.update (cacheOf m p.blockLen T) (nd m p.blockLen u) (some v))).map
                  (fun x => (ans v xs, x)) from by
            funext v
            rw [relC, cacheOf_append m p.blockLen T u v hu hb hlk]]
          rw [hac, ← PMF.bind_pure_comp]
          refine congrArg (PMF.bind _) ?_
          funext R
          simp only [Function.comp_apply, PMF.pure_map])
    A (PrefixFreePRF.paramsWord p) [] [] trivial
  unfold nodeOut eagerOut
  rw [h]
  have hrel : relC (β := β) m p.blockLen [] = Probability.PMF.uniformOfFintype ((Fin m → Fin p.blockLen → Bool) → β) := by
    have : cacheOf (β := β) m p.blockLen [] = fun _ => none := by funext d; rfl
    simp only [relC, this, RandomOracle.complete_empty, distU]
    exact Probability.PMF.pi_uniformOfFintype
  rw [hrel]
  refine congrArg (fun k => PMF.bind _ k) ?_
  funext R
  exact pfW_unit p (fun R xs => eagerG p.outLen m p.blockLen t ans R xs) A _ [] R

end LazyEager

/-! ### One more level -/

/-- `X^j × X ≃ X^{j+1}` on typed nodes. -/
def snocE (j n : ℕ) : (Fin j → Fin n → Bool) × (Fin n → Bool) ≃ (Fin (j + 1) → Fin n → Bool) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Fin n → Bool)

/-- `Funs[X^{j+1}, β] ≃ Funs[X^j, Funs[X, β]]`. -/
def levelE (j n : ℕ) (β : Type) :
    ((Fin (j + 1) → Fin n → Bool) → β) ≃ ((Fin j → Fin n → Bool) → (Fin n → Bool) → β) :=
  (Equiv.arrowCongr (snocE j n).symm (Equiv.refl β)).trans (Equiv.curry _ _ _)

theorem levelE_apply (j n : ℕ) (β : Type) (K : (Fin (j + 1) → Fin n → Bool) → β)
    (d : Fin j → Fin n → Bool) (a : Fin n → Bool) : levelE j n β K d a = K (Fin.snoc d a) := by
  simp [levelE, snocE, Fin.snocEquiv]

theorem nd_take_succ (j n : ℕ) (xs : List (List Bool)) (hx : j < xs.length) :
    nd (j + 1) n (xs.take (j + 1)) =
      Fin.snoc (α := fun _ => Fin n → Bool) (nd j n (xs.take j)) (PRF.wordFun n (xs.getD j [])) := by
  funext i b
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · simp [nd, PRF.wordFun, List.getD_eq_getElem?_getD, List.getElem?_take]
  · simp only [Fin.snoc_castSucc]
    simp [nd, List.getD_eq_getElem?_getD, List.getElem?_take, i'.isLt, Nat.lt_succ_of_lt i'.isLt]

end Foundations.Cascade
