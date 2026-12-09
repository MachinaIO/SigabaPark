import Definitions.Def_Foundations_Impl_GGM_Hybrid

/-!
# The GGM reduction (Theorem 4.10): the challenger simulated by `B`, on one explicit state

Boneh–Shoup (v0.6), proof of Theorem 4.10 (pp. 149–151). The reduction law `GGM.redLaw`
(`Def_Foundations_Impl_GGM_Hybrid`) describes `B` as: draw the level `ω` and the position `i`, then
run `A` against the lazy table challenger `lazyO` at level `ω` with the value laws `selR i r`
(uniform pairs before `i`, the challenge `r` at `i`, `G(s)` for fresh seeds `s` after `i`), or a
lazy random function for `ω ≥ ℓ`. A machine realizing `B` keeps **one** state for all levels and
cannot evaluate `G` when it stores a value. This file gives that state and its oracle, and proves
that it has the law `redOut` of the reduction:

* `RSt`: the level `ω` (unbounded: `ω ≥ ℓ` is the *top* mode), the position `i`, the challenge
  `r`, a **capacity** `cap` and the table `T` of the nodes of level `j = min ω ℓ` seen so far, in
  order of first appearance; a value is tagged: `(false, w)` a pair `w ∈ {0,1}^{2n}`, `(true, s)` a
  seed `s ∈ {0,1}^n` standing for the pair `G(s)` (or, in the top mode, for the label `s` itself);
* `hO n f ℓ`: a query `x ∈ {0,1}^ℓ` (others get the empty word) with `u = x[0 .. j)` is answered
  from the value `v` of `u` (`ansV`): `G*(s, x[j ..])` for a seed `s`, `G*(w_{x_j}, x[j + 1 ..])`
  for a pair `w`; a new node gets `v ← selV` (pair / `r` / seed by position, seeds in the top
  mode) **if the table has fewer than `cap` entries**, and the empty answer otherwise (so that the
  encoded states of a machine stay bounded);
* `runWith_hO_out` (**the law**): from the initial state `init ω i r N` with `A.time < N`, the
  output law of `A` is `redOut n f ℓ A w₀ ω i r`. Proof: the capacity is never reached (a
  generic query bound, `final_mono`, and `PRFMAC.runWith_agree`), then the tagged table is the
  table of `lazyO` relabelled by `s ↦ G(s)` (`ProbOracleComp.runWith_map_state_of_invariant`,
  as in `lazy_seed_pair`).
* `redLaw_eq_init`: hence `redLaw` is the law of `A` against `hO` from `init ω i r N` after
  drawing `ω` and `i`, for every capacity `N > A.time`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.GGM

open SigabaNeo Cslib
open scoped ENNReal

/-! ### A generic query bound -/

/-- **A query bound on the oracle state**: if every answer preserves `P` and raises the measure `μ`
by at most one, every final state of a run of `A` satisfies `P` and has `μ ≤ μ s₀ + A.time`. -/
theorem final_mono {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) (μ : σ → ℕ)
    (P : σ → Prop) (hO : ∀ q s, P s → ∀ y ∈ (O q s).support, P y.2 ∧ μ y.2 ≤ μ s + 1)
    (A : Machine 1) (w0 : List Bool) (s0 : σ) (hs0 : P s0) :
    ∀ x ∈ (A.runWith O w0 s0).support, P x.2 ∧ μ x.2 ≤ μ s0 + A.time := by
  intro x hx
  rw [Machine.runWith, ← ProbOracleComp.run_interpret_withTranscript _ _ s0 []] at hx
  obtain ⟨⟨r, T, tr⟩, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  have hinv := ProbOracleComp.runWith_invariant
    (OracleComp.withTranscript O)
    (fun st => P st.1 ∧ μ st.1 ≤ μ s0 + st.2.length) (by
      rintro q ⟨T₀, tr₀⟩ hT₀ a ⟨T₁, tr₁⟩ hmem
      simp only [OracleComp.withTranscript] at hmem
      obtain ⟨⟨a', T'⟩, hT', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      simp only [Prod.mk.injEq] at heq
      obtain ⟨-, rfl, rfl⟩ := heq
      obtain ⟨h1, h2⟩ := hO q T₀ hT₀.1 _ hT'
      simp only at h1 h2 hT₀ ⊢
      simp only [List.length_cons]
      have h3 := hT₀.2
      exact ⟨h1, by omega⟩)
    (A.machine.runOracle A.time w0) (s0, []) (by simp [hs0]) r (T, tr) hy
  have hq := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time w0).1
  have htr := hq.length_transcript_le O hy
  simp only at hinv ⊢
  exact ⟨hinv.1, by omega⟩

/-! ### The state and the oracle -/

/-- The tagged tables: `(node, (isSeed, word))`. -/
abbrev VTable := List (List Bool × (Bool × List Bool))

/-- The value of the node `u` in a tagged table, if any. -/
def lookV (T : VTable) (u : List Bool) : Option (Bool × List Bool) :=
  (T.find? fun e => decide (e.1 = u)).map Prod.snd

/-- **The state of the simulated challenger.** -/
structure RSt where
  /-- The level `ω` drawn by `B` (`ω ≥ ℓ`: the top mode). -/
  w : ℕ
  /-- The position `i` drawn by `B`. -/
  i : ℕ
  /-- The challenge `r`. -/
  r : List Bool
  /-- The capacity of the table. -/
  cap : ℕ
  /-- The table. -/
  T : VTable

/-- The level of the nodes: `min ω ℓ`. -/
def lev (ell : ℕ) (st : RSt) : ℕ := if ell ≤ st.w then ell else st.w

variable (n : ℕ) (f : List Bool → List Bool) (ell : ℕ)

/-- The law of the value of the `c`-th new node: in the top mode a seed; otherwise a uniform pair
before `i`, the challenge at `i`, a seed after `i`. -/
noncomputable def selV (st : RSt) (c : ℕ) : PMF (Bool × List Bool) :=
  if ell ≤ st.w then (uniformWord n).map fun s => (true, s)
  else if c < st.i then (uniformWord (n + n)).map fun w => (false, w)
  else if c = st.i then PMF.pure (false, st.r)
  else (uniformWord n).map fun s => (true, s)

/-- The answer from the value `v` of the node `x[0 .. j)`. -/
def ansV (j : ℕ) (v : Bool × List Bool) (x : List Bool) : List Bool :=
  if v.1 then gstar n f v.2 (x.drop j) else ansP n f j v.2 x

/-- **The simulated challenger**, with the capacity. -/
noncomputable def hO : Fin 1 × List Bool → StateT RSt PMF (List Bool) := fun q st =>
  if q.2.length = ell then
    match lookV st.T (q.2.take (lev ell st)) with
    | some v => PMF.pure (ansV n f (lev ell st) v q.2, st)
    | none =>
      if st.T.length < st.cap then
        (selV n ell st st.T.length).map fun v =>
          (ansV n f (lev ell st) v q.2, { st with T := st.T ++ [(q.2.take (lev ell st), v)] })
      else PMF.pure ([], st)
  else PMF.pure ([], st)

/-- The simulated challenger without the capacity. -/
noncomputable def hOinf : Fin 1 × List Bool → StateT RSt PMF (List Bool) := fun q st =>
  if q.2.length = ell then
    match lookV st.T (q.2.take (lev ell st)) with
    | some v => PMF.pure (ansV n f (lev ell st) v q.2, st)
    | none =>
      (selV n ell st st.T.length).map fun v =>
        (ansV n f (lev ell st) v q.2, { st with T := st.T ++ [(q.2.take (lev ell st), v)] })
  else PMF.pure ([], st)

/-- **The initial state** for the level `ω`, the position `i`, the challenge `r` and the
capacity `N`. -/
def init (ω i : ℕ) (r : List Bool) (N : ℕ) : RSt := { w := ω, i := i, r := r, cap := N, T := [] }

/-! ### The capacity is never reached -/

theorem hO_support (q : Fin 1 × List Bool) (st : RSt) :
    ∀ y ∈ (hO n f ell q st).support, y.2.w = st.w ∧ y.2.i = st.i ∧ y.2.r = st.r ∧
      y.2.cap = st.cap ∧ (y.2.T = st.T ∨ (st.T.length < st.cap ∧
        ∃ v, y.2.T = st.T ++ [(q.2.take (lev ell st), v)])) := by
  intro y hy
  unfold hO at hy
  by_cases hq : q.2.length = ell
  · rw [if_pos hq] at hy
    cases hl : lookV st.T (q.2.take (lev ell st)) with
    | some v =>
      simp only [hl] at hy
      rw [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; simp
    | none =>
      simp only [hl] at hy
      by_cases hc : st.T.length < st.cap
      · rw [if_pos hc] at hy
        obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
        exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨hc, v, rfl⟩⟩
      · rw [if_neg hc] at hy
        rw [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; simp
  · rw [if_neg hq] at hy
    rw [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; simp

theorem hOinf_support (q : Fin 1 × List Bool) (st : RSt) :
    ∀ y ∈ (hOinf n f ell q st).support, y.2.w = st.w ∧ y.2.i = st.i ∧ y.2.r = st.r ∧
      y.2.cap = st.cap ∧ (y.2.T = st.T ∨ ∃ v ∈ (selV n ell st st.T.length).support,
        y.2.T = st.T ++ [(q.2.take (lev ell st), v)]) := by
  intro y hy
  unfold hOinf at hy
  by_cases hq : q.2.length = ell
  · rw [if_pos hq] at hy
    cases hl : lookV st.T (q.2.take (lev ell st)) with
    | some v =>
      simp only [hl] at hy
      rw [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; simp
    | none =>
      simp only [hl] at hy
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨v, hv, rfl⟩⟩
  · rw [if_neg hq] at hy
    rw [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; simp

theorem lookV_mem {T : VTable} {u : List Bool} {v : Bool × List Bool} (h : lookV T u = some v) :
    (u, v) ∈ T := by
  unfold lookV at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.mem_of_find?_eq_some he
  have h2 := List.find?_some he
  simp only [decide_eq_true_eq] at h2
  rw [← h2]
  exact h1

/-- **The capacity is never reached** when it exceeds `A`'s clock. -/
theorem runWith_hO_eq (A : Machine 1) (w0 : List Bool) (st : RSt) (hT : st.T = [])
    (hN : A.time < st.cap) :
    A.runWith (hO n f ell) w0 st = A.runWith (hOinf n f ell) w0 st := by
  let G : RSt → Prop := fun s => s.T.length < s.cap
  have hbad : ∀ q s, ¬ G s → ∀ y ∈ (hO n f ell q s).support, ¬ G y.2 := by
    intro q s hs y hy
    obtain ⟨-, -, -, hc, hT'⟩ := hO_support n f ell q s y hy
    simp only [G] at hs ⊢
    rcases hT' with h | ⟨hlt, -⟩
    · rw [h, hc]; exact hs
    · exact absurd hlt hs
  have hbad' : ∀ q s, ¬ G s → ∀ y ∈ (hOinf n f ell q s).support, ¬ G y.2 := by
    intro q s hs y hy
    obtain ⟨-, -, -, hc, hT'⟩ := hOinf_support n f ell q s y hy
    simp only [G] at hs ⊢
    rcases hT' with h | ⟨v, -, h⟩
    · rw [h, hc]; exact hs
    · rw [h, hc, List.length_append]; omega
  have hag : ∀ q s, G s → ∀ y, G y.2 → hO n f ell q s y = hOinf n f ell q s y := by
    intro q s hs y _
    simp only [G] at hs
    unfold hO hOinf
    by_cases hq : q.2.length = ell
    · rw [if_pos hq, if_pos hq]
      cases hl : lookV s.T (q.2.take (lev ell s)) with
      | some v => rfl
      | none => simp only [if_pos hs]
    · rw [if_neg hq, if_neg hq]
  have hrun := PRFMAC.runWith_agree (hO n f ell) (hOinf n f ell) G hbad hbad' hag
    (A.machine.runOracle A.time w0) st
  let μ : RSt → ℕ := fun s => s.T.length
  let P : RSt → Prop := fun s => s.cap = st.cap
  have hfin : ∀ O : Fin 1 × List Bool → StateT RSt PMF (List Bool),
      (∀ q s, P s → ∀ y ∈ (O q s).support, P y.2 ∧ μ y.2 ≤ μ s + 1) →
      ∀ x ∈ (A.runWith O w0 st).support, G x.2 := by
    intro O hO' x hx
    obtain ⟨h1, h2⟩ := final_mono O μ P hO' A w0 st rfl x hx
    simp only [μ, P, G, hT] at h1 h2 ⊢
    rw [h1]; simp at h2; omega
  have f1 := hfin (hO n f ell) (by
    intro q s hs y hy
    obtain ⟨-, -, -, hc, hT'⟩ := hO_support n f ell q s y hy
    refine ⟨hc.trans hs, ?_⟩
    rcases hT' with h | ⟨-, v, h⟩ <;> simp [μ, h])
  have f2 := hfin (hOinf n f ell) (by
    intro q s hs y hy
    obtain ⟨-, -, -, hc, hT'⟩ := hOinf_support n f ell q s y hy
    refine ⟨hc.trans hs, ?_⟩
    rcases hT' with h | ⟨v, -, h⟩ <;> simp [μ, h])
  ext x
  by_cases hx : G x.2
  · exact hrun x hx
  · have h1 : A.runWith (hO n f ell) w0 st x = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun hm => hx (f1 x hm)
    have h2 : A.runWith (hOinf n f ell) w0 st x = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun hm => hx (f2 x hm)
    rw [h1, h2]

/-! ### Relabelling the tagged table -/

theorem lookV_map (T : VTable) (g : Bool × List Bool → List Bool) (u : List Bool) :
    look (T.map fun e => (e.1, g e.2)) u = (lookV T u).map g := by
  unfold look lookV
  rw [List.find?_map]
  simp only [Function.comp_def]
  cases T.find? (fun e => decide (e.1 = u)) <;> rfl

/-- The relabelling of a value below the top: a seed `s` stands for the pair `G(s)`. -/
def relP (v : Bool × List Bool) : List Bool := if v.1 then f v.2 else v.2

/-- The relabelling of the table below the top. -/
def repP (st : RSt) : Table := st.T.map fun e => (e.1, relP f e.2)

/-- The relabelling of the table in the top mode: the seed is the label. -/
def repS (st : RSt) : Table := st.T.map fun e => (e.1, e.2.2)

theorem ansV_relP (j : ℕ) (hj : j < ell) (v : Bool × List Bool) (x : List Bool)
    (hx : x.length = ell) : ansV n f j v x = ansP n f j (relP f v) x := by
  unfold ansV relP
  rcases v with ⟨b, w⟩
  cases b
  · rfl
  · simp only [if_true]
    rw [ansP_f n f ell j hj w x hx]
    rfl

theorem selV_relP (st : RSt) (hw : st.w < ell) (c : ℕ) :
    (selV n ell st c).map (relP f) = selR n f st.i st.r c := by
  unfold selV selR
  rw [if_neg (by omega)]
  split_ifs <;> simp [PMF.map_comp, Function.comp_def, relP] <;> exact PMF.map_id _

/-- **Below the top**, the simulated challenger (without capacity) is `lazyO` at level `ω` with
the value laws `selR i r`, relabelled. -/
theorem runWith_hOinf_low (A : Machine 1) (w0 : List Bool) (ω i : ℕ) (r : List Bool) (N : ℕ)
    (hω : ω < ell) :
    (A.runWith (hOinf n f ell) w0 (init ω i r N)).map Prod.fst =
      lazyOut ell ω (ansP n f ω) (selR n f i r) A w0 := by
  let Inv : RSt → Prop := fun s => s.w = ω ∧ s.i = i ∧ s.r = r
  have hlev : ∀ s : RSt, Inv s → lev ell s = ω := by
    intro s hs; unfold lev; rw [if_neg (by rw [hs.1]; omega), hs.1]
  have hms := ProbOracleComp.runWith_map_state_of_invariant (hOinf n f ell)
    (lazyO ell ω (ansP n f ω) (selR n f i r)) (repP f) Inv
    (by
      intro q s hs a s' hm
      obtain ⟨h1, h2, h3, -, -⟩ := hOinf_support n f ell q s (a, s') hm
      exact ⟨h1.trans hs.1, h2.trans hs.2.1, h3.trans hs.2.2⟩)
    (by
      rintro ⟨o, x⟩ s hs
      have hl := hlev s hs
      unfold hOinf lazyO
      simp only [hl]
      by_cases hx : x.length = ell
      · rw [if_pos hx, if_pos hx]
        show _ = match look (s.T.map fun e => (e.1, relP f e.2)) (x.take ω) with
          | some w => _ | none => _
        rw [lookV_map]
        cases lookV s.T (x.take ω) with
        | some v =>
          simp only [Option.map_some, PMF.pure_map]
          rw [ansV_relP n f ell ω hω v x hx]
        | none =>
          simp only [Option.map_none]
          have hsel := selV_relP n f ell s (by rw [hs.1]; exact hω) s.T.length
          rw [hs.2.1, hs.2.2] at hsel
          have hlen : (repP f s).length = s.T.length := by simp [repP]
          rw [hlen, ← hsel, PMF.map_comp, PMF.map_comp]
          congr 1
          funext v
          simp [repP, ansV_relP n f ell ω hω v x hx]
      · rw [if_neg hx, if_neg hx, PMF.pure_map])
    (A.machine.runOracle A.time w0) (init ω i r N) ⟨rfl, rfl, rfl⟩
  unfold lazyOut
  rw [Machine.runWith, Machine.runWith, ← show repP f (init ω i r N) = [] from rfl, ← hms,
    PMF.map_comp]
  rfl

/-- **In the top mode**, the simulated challenger (without capacity) is the lazy random function
`lazyO ℓ ℓ (ansS ℓ)` with uniform labels. -/
theorem runWith_hOinf_top (A : Machine 1) (w0 : List Bool) (ω i : ℕ) (r : List Bool) (N : ℕ)
    (hω : ell ≤ ω) :
    (A.runWith (hOinf n f ell) w0 (init ω i r N)).map Prod.fst =
      lazyOut ell ell (ansS n f ell) (fun _ => uniformWord n) A w0 := by
  let Inv : RSt → Prop := fun s => ell ≤ s.w ∧ ∀ e ∈ s.T, e.2.1 = true
  have hlev : ∀ s : RSt, Inv s → lev ell s = ell := by
    intro s hs; unfold lev; rw [if_pos hs.1]
  have hms := ProbOracleComp.runWith_map_state_of_invariant (hOinf n f ell)
    (lazyO ell ell (ansS n f ell) (fun _ => uniformWord n)) repS Inv
    (by
      intro q s hs a s' hm
      obtain ⟨h1, -, -, -, h5⟩ := hOinf_support n f ell q s (a, s') hm
      refine ⟨h1 ▸ hs.1, ?_⟩
      rcases h5 with h | ⟨v, hv, h⟩
      · rw [show s'.T = s.T from h]; exact hs.2
      · rw [show s'.T = s.T ++ [(q.2.take (lev ell s), v)] from h]
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact hs.2 e he
        · rw [List.mem_singleton.mp he]
          unfold selV at hv
          rw [if_pos hs.1] at hv
          obtain ⟨s0, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
          rfl)
    (by
      rintro ⟨o, x⟩ s hs
      have hl := hlev s hs
      unfold hOinf lazyO
      simp only [hl]
      by_cases hx : x.length = ell
      · rw [if_pos hx, if_pos hx]
        show _ = match look (s.T.map fun e => (e.1, e.2.2)) (x.take ell) with
          | some w => _ | none => _
        rw [lookV_map]
        cases hv : lookV s.T (x.take ell) with
        | some v =>
          simp only [Option.map_some, PMF.pure_map]
          have hv1 : v.1 = true := hs.2 _ (lookV_mem hv)
          simp [ansV, hv1, ansS]
        | none =>
          simp only [Option.map_none]
          unfold selV
          rw [if_pos hs.1, PMF.map_comp, PMF.map_comp]
          congr 1
          funext v
          simp [repS, ansV, ansS]
      · rw [if_neg hx, if_neg hx, PMF.pure_map])
    (A.machine.runOracle A.time w0) (init ω i r N) ⟨hω, by simp [init]⟩
  unfold lazyOut
  rw [Machine.runWith, Machine.runWith, ← show repS (init ω i r N) = [] from rfl, ← hms,
    PMF.map_comp]
  rfl

/-- **The law of the simulated challenger**: from `init ω i r N` with `A.time < N`, `A`'s output
law is `B`'s law `redOut` at `(ω, i)` on the challenge `r`. -/
theorem runWith_hO_out (A : Machine 1) (w0 : List Bool) (ω i : ℕ) (r : List Bool) (N : ℕ)
    (hN : A.time < N) :
    (A.runWith (hO n f ell) w0 (init ω i r N)).map Prod.fst = redOut n f ell A w0 ω i r := by
  rw [runWith_hO_eq n f ell A w0 _ rfl hN]
  unfold redOut
  split_ifs with hω
  · exact runWith_hOinf_low n f ell A w0 ω i r N hω
  · exact runWith_hOinf_top n f ell A w0 ω i r N (by omega)

/-- **`B`'s law from the simulated challenger**: for every capacity `N > A.time`, `redLaw` is `A`
against `hO` from `init ω i r N`, after drawing `ω` and `i`. -/
theorem redLaw_eq_init (p : PRG.Params) (secBits' t1 t2 : ℕ) (f : List Bool → List Bool)
    (A : Machine 1) (r : List Bool) (N : ℕ) (hN : A.time < N) :
    redLaw p ell secBits' t1 t2 f A r =
      (NumberKit.expSampler (2 ^ t1) t1).bind fun ω =>
        (NumberKit.expSampler (2 ^ t2) t2).bind fun i =>
          (A.runWith (hO p.seedLen f ell) (PRF.paramsWord (prfParams p ell secBits'))
            (init ω i r N)).map Prod.fst := by
  unfold redLaw
  congr 1; funext ω; congr 1; funext i
  rw [runWith_hO_out p.seedLen f ell A _ ω i r N hN]

end Foundations.GGM
