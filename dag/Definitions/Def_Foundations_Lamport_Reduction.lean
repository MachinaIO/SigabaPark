import Definitions.Def_Foundations_Lamport_SecurityN
import Definitions.Def_Foundations_StreamCipher_Reduction
import Definitions.Def_Foundations_DH_Machines

/-!
# The reduction of Theorem 14.1 (Lamport) as an explicit machine, from kits

Boneh–Shoup (v0.6), Section 14.1, proof of **Theorem 14.1** (p. 584): from a one-time forger `A`
the proof builds an adversary `B` of the one-way game (Attack Game 14.1 with `d = 1`). This file
builds `B : Machine 1` from `A`, from the machine `g` of the one-way function and from two kits
(structures with a specification), and proves the reduction law `Lamport.ReductionLawN` of
`Def_Foundations_Lamport_SecurityN` with `cost B ≤ F · cost(g)^{2v} · cost A`.

## The machine `B`

1. `B` queries its challenger with `1^1` and gets `y = f(x)` (the outer **fetch**, `QFetchKit`
   with `ops = 0`); everything after the query is a machine `C` without channels run on `y`.
2. `C = Pre ⨟ (Inl ⨟ Post)` (`Machine.andThenLin`):
   * `Pre` samples `j ← expSampler (2v) t` (`t` fair coins `r`, `j = r mod 2v`) and
     `xs ←R ({0,1}^n)^{2v}` with one fixed randomized machine (`Glue.randM`), computes the public
     key `xs.map f` with `2v` calls of `g` (the chain `Lamport.reps` of
     `Def_Foundations_Lamport_Machines`), and outputs the encoded simulation state
     `encSt (a, j, xs, false)` with `a = advInput p ((xs.map f).set j y)` (`A`'s input);
     for `n = 0` a single fixed randomized machine does all this;
   * `Inl` is the core's inlined machine `Machine.inlineOracleInit` of `A' = F 1 [] N A` (the
     inner **fetch**: `A'` first queries a new channel `1` with the empty word and runs `A` on
     the answer) against the joint oracle `jointO`: channel `1` answers `a` from the state,
     channel `0` answers the first signing query `m` with `simAns j xs m` (the handler routines:
     `HandlerKit`); the inlined machine outputs `pairOut o (encSt s)`;
   * `Post` (a fixed machine, `Glue.fixM`) outputs `postN p j o` (`Lamport.postN`).
3. For `v = 0`, `B` makes its query and outputs the empty word.

## Kits

* `QFetchKit c`: a machine transformer `F ops w N : Machine ops → Machine (ops + 1)` such that
  `F ops w N A` first queries its new channel `ops` with the fixed word `w` and then runs `A` on
  the answer (of at most `N` bits), `A`'s channels being the first `ops` channels, with
  `cost ≤ c ops |w| N · cost A`. (It generalizes `ElGamalR.FetchKit`.)
* `HandlerKit p`: handler routines of the joint oracle `jointO p` on the encoded states
  satisfying `InvSt p`, within `q₀ + q₁ |query|` steps (`SigabaNeo.HandlesP`).

Both kits are independent of `A`, `g` and `f`. They are built in `Def_Foundations_QFetch`
(`QFetch.kit`) and `Def_Foundations_LamportR_Handler` (`LamportH.kit`); their existence is also
stated by the theorem nodes `Foundations.LamportR.qFetchKit_exists` and
`Foundations.LamportR.handlerKit_exists`.

## Main results

* `reductionLawN_machB`: `ReductionLawN p (owParams k n) g f (expSampler (2v) t) A (machB …)`;
* `cost_machB_le`: `cost ≤ redF … · cost(g)^{2v} · cost A`, `redF` depending only on `p, k, t`
  and the kits;
* `reduction_of_kits`: the statement of `Foundations.Lamport.reduction_exists_poly` from the
  kits.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.LamportR

open SigabaNeo SigabaNeo.Inline Cslib Foundations.Lamport Foundations.Glue
open scoped ENNReal

/-! ### Machines without channels against an oracle -/

/-- A machine without channels leaves the oracle state alone. -/
theorem runWith_closed {σ : Type} (C : Machine) (O : Fin 0 × List Bool → StateT σ PMF (List Bool))
    (x : List Bool) (s : σ) : C.runWith O x s = (C.run x).map (fun o => (o, s)) := by
  unfold Machine.runWith Machine.run
  rw [MultiTapePTM.runOracle_fin_zero, ProbOracleComp.runWith_sample]

/-! ### The fetch kit -/

/-- **The fetch kit**: `F ops w N A` queries its new channel `ops` (`Fin.last ops`) with `w`, then
runs `A` on the answer (when it has at most `N` bits) with `A`'s channels the first `ops`
channels; `cost ≤ c ops |w| N · cost A`. -/
structure QFetchKit (c : ℕ → ℕ → ℕ → ℕ) where
  /-- The transformer. -/
  F : (ops : ℕ) → List Bool → ℕ → Machine ops → Machine (ops + 1)
  /-- Its law. -/
  law : ∀ (ops : ℕ) (w : List Bool) (N : ℕ) (A : Machine ops) (σ : Type)
    (O : Fin (ops + 1) × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (s : σ),
    (∀ r ∈ (O (Fin.last ops, w) s).support, r.1.length ≤ N) →
    (F ops w N A).runWith O x s =
      (O (Fin.last ops, w) s).bind fun r => A.runWith (fun q => O (q.1.castSucc, q.2)) r.1 r.2
  /-- Its cost. -/
  cost_le : ∀ (ops : ℕ) (w : List Bool) (N : ℕ) (A : Machine ops),
    (F ops w N A).cost ≤ c ops w.length N * A.cost

/-! ### The simulation state and the joint oracle -/

/-- The state of `B`'s simulation: `A`'s input `a`, the position `j`, the keys `xs`, and whether
the signing query has been answered. -/
abbrev St := List Bool × ℕ × List (List Bool) × Bool

/-- The encoding of the states: `⟨a, 1^j, ⟨xs⟩, [answered]⟩`. -/
def encSt (s : St) : List Bool :=
  encodeTuple [s.1, List.replicate s.2.1 true, encodeTuple s.2.2.1, [s.2.2.2]]

/-- **The joint oracle** of the inner fetch and of the simulated signing challenger: channel `1`
answers the empty query with `A`'s input `a` (other queries with the empty word); channel `0`
answers the first message `m` with `simAns j xs m` and records that it answered; other queries
get the empty word. -/
noncomputable def jointO (p : Params) : Fin 2 × List Bool → StateT St PMF (List Bool) :=
  fun q s =>
    if q.1 = 1 then
      (if q.2 = [] then PMF.pure (s.1, s) else PMF.pure ([], s))
    else if Signature.IsMsg (sigParams p) q.2 ∧ s.2.2.2 = false then
      PMF.pure (simAns s.2.1 s.2.2.1 q.2, (s.1, s.2.1, s.2.2.1, true))
    else PMF.pure ([], s)

/-- The length of `A`'s input on public keys of `2v` words of `n` bits. -/
def advLen (p : Params) : ℕ :=
  (advInput p (List.replicate (2 * p.msgLen) (List.replicate p.len false))).length

theorem length_advInput (p : Params) (ys : List (List Bool)) (hl : ys.length = 2 * p.msgLen)
    (hw : ∀ y ∈ ys, y.length = p.len) : (advInput p ys).length = advLen p := by
  have h1 := length_encodeTuple_eq ys p.len hw
  have h2 := length_encodeTuple_eq (List.replicate (2 * p.msgLen) (List.replicate p.len false))
    p.len (fun y hy => by rw [(List.mem_replicate.1 hy).2]; simp)
  rw [advLen, advInput, advInput, PRFMAC.length_two, PRFMAC.length_two, h1, h2, hl]
  simp

/-- **The invariant** of the simulation states: `A`'s input is short, `j < 2v`, and `xs` holds
`2v` words of `n` bits. -/
structure InvSt (p : Params) (s : St) : Prop where
  adv : s.1.length ≤ advLen p
  pos : s.2.1 < 2 * p.msgLen
  keys : s.2.2.1.length = 2 * p.msgLen
  words : ∀ x ∈ s.2.2.1, x.length = p.len

/-- The bound on the answers of the joint oracle. -/
def ansBound (p : Params) : ℕ := advLen p + p.msgLen * (2 * p.len + 1)

/-- The bound on the encoded states. -/
def stLen (p : Params) : ℕ :=
  2 * advLen p + 2 * (2 * p.msgLen) + 2 * (2 * p.msgLen * (2 * p.len + 1)) + 6

theorem length_encSt (s : St) : (encSt s).length =
    2 * s.1.length + 2 * s.2.1 + 2 * (encodeTuple s.2.2.1).length + 6 := by
  rw [encSt, PRFMAC.length_four]
  simp

theorem length_encSt_le (p : Params) (s : St) (hs : InvSt p s) : (encSt s).length ≤ stLen p := by
  rw [length_encSt, length_encodeTuple_eq _ p.len hs.words, hs.keys, stLen]
  have := hs.adv
  have := hs.pos
  omega

theorem length_simAns_le (p : Params) (j : ℕ) (xs : List (List Bool)) (m : List Bool)
    (hw : ∀ x ∈ xs, x.length = p.len) (hm : m.length = p.msgLen) :
    (simAns j xs m).length ≤ p.msgLen * (2 * p.len + 1) := by
  unfold simAns
  split_ifs
  · simp
  · unfold realAns
    have h := length_encodeTuple_le (selectKeys xs m) p.len (fun a ha => by
      simp only [selectKeys, List.mem_map, List.mem_range] at ha
      obtain ⟨i, -, rfl⟩ := ha
      by_cases hi : pos i (m.getD i false) < xs.length
      · rw [List.getD_eq_getElem _ _ hi]; exact (hw _ (List.getElem_mem hi)).le
      · rw [List.getD_eq_default _ _ (by omega)]; simp)
    simpa [selectKeys, hm] using h

/-! ### The handler kit -/

/-- **The handler kit** of the joint oracle: routines (one per channel) realizing `jointO p` on
the encoded states satisfying `InvSt p`, within `q₀ + q₁ |query|` steps. -/
structure HandlerKit (p : Params) where
  /-- The number of scratch tapes. -/
  m : ℕ
  /-- The routines. -/
  H : Fin 2 → Routine (m + 3)
  /-- The constant part of the halting bound. -/
  q₀ : ℕ
  /-- The slope of the halting bound. -/
  q₁ : ℕ
  /-- The routines realize the joint oracle. -/
  runs : ∀ (o : Fin 2) (b : List Bool) (s : St), InvSt p s →
    (H o).RunsIn (q₀ + q₁ * b.length) (layout b [] (encSt s))
      ((jointO p (o, b) s).map fun r => layout b r.1 (encSt r.2))

theorem inv_jointO (p : Params) (o : Fin 2) (b : List Bool) (s : St) (hs : InvSt p s)
    (r : List Bool × St) (hr : r ∈ (jointO p (o, b) s).support) :
    InvSt p r.2 ∧ r.1.length ≤ ansBound p := by
  unfold jointO at hr
  simp only at hr
  split_ifs at hr with h1 h2 h3 <;> rw [PMF.mem_support_pure_iff] at hr <;> subst hr
  · exact ⟨hs, by have := hs.adv; simp only [ansBound]; omega⟩
  · exact ⟨hs, by simp⟩
  · refine ⟨⟨hs.adv, hs.pos, hs.keys, hs.words⟩, ?_⟩
    have := length_simAns_le p s.2.1 s.2.2.1 b hs.words (isMsg_sigParams.1 h3.1)
    simp only [ansBound]
    omega
  · exact ⟨hs, by simp⟩

/-- The routines of the kit handle the joint oracle for every oracle machine. -/
theorem handlesP (p : Params) (HK : HandlerKit p) (A : Machine 2) :
    HandlesP A HK.H (jointO p) encSt (InvSt p) HK.q₀ HK.q₁ (ansBound p) where
  runs o b s _ hs := HK.runs o b s hs
  inv o b s _ hs r hr := inv_jointO p o b s hs r hr

/-! ### Relabelling the simulated challenger -/

/-- The joint state of a log of the one-time signing challenger. -/
def rel (a : List Bool) (j : ℕ) (xs : List (List Bool)) (log : Log) : St :=
  (a, j, xs, decide (log ≠ []))

theorem jointO_rel (p : Params) (a : List Bool) (j : ℕ) (xs : List (List Bool))
    (q : Fin 1 × List Bool) (log : Log) :
    jointO p (q.1.castSucc, q.2) (rel a j xs log) =
      (oracleWith p (simAns j xs) q log).map (fun x => (x.1, rel a j xs x.2)) := by
  have h1 : (q.1.castSucc : Fin 2) ≠ 1 := by
    have : q.1 = 0 := Subsingleton.elim _ _
    rw [this]; decide
  unfold jointO oracleWith
  simp only [h1, if_false]
  by_cases hm : Signature.IsMsg (sigParams p) q.2
  · by_cases hl : log = []
    · subst hl
      simp [hm, rel]
    · have hl' : ¬ log.length < 1 := by
        intro h; exact hl (List.length_eq_zero_iff.mp (by omega))
      simp [hm, rel, hl, hl']
  · simp [hm, rel]

/-- **`A` against the joint oracle** runs as in `B`'s simulation, up to relabelling the state. -/
theorem runWith_jointO (p : Params) (A : Machine 1) (a : List Bool) (j : ℕ)
    (xs : List (List Bool)) :
    A.runWith (fun q => jointO p (q.1.castSucc, q.2)) a (a, j, xs, false) =
      (A.runWith (oracleWith p (simAns j xs)) a []).map (fun x => (x.1, rel a j xs x.2)) := by
  unfold Machine.runWith
  exact OneShot.runWith_relabel _ _ (rel a j xs) (fun q log => jointO_rel p a j xs q log) _ []

/-! ### The post-processing -/

theorem encSt_pos {s s' : St} (h : encSt s = encSt s') : s.2.1 = s'.2.1 := by
  have h' := congrArg decL h
  simp only [encSt, decL_encodeTuple] at h'
  have := congrArg (fun l => (l.getD 1 []).length) h'
  simpa using this

open Classical in
/-- `postN p j o` of the decoded `pairOut o (encSt s)` (`j` the position of `s`). -/
noncomputable def postF (p : Params) (w : List Bool) : List Bool :=
  if h : ∃ os : List Bool × St, pairOut os.1 (encSt os.2) = w then
    postN p (Classical.choose h).2.2.1 (Classical.choose h).1
  else []

theorem postF_pairOut (p : Params) (o : List Bool) (s : St) :
    postF p (pairOut o (encSt s)) = postN p s.2.1 o := by
  have h : ∃ os : List Bool × St, pairOut os.1 (encSt os.2) = pairOut o (encSt s) := ⟨(o, s), rfl⟩
  rw [postF, dif_pos h]
  obtain ⟨h1, h2⟩ := pairOut_injective (Classical.choose_spec h)
  rw [h1, encSt_pos h2]

/-- The fixed machine of the post-processing. -/
noncomputable def postM (p : Params) : Machine :=
  fixM (canonLen p + 2 + 2 * stLen p) (postF p) []

theorem length_pairOut (o u : List Bool) : (pairOut o u).length = o.length + 2 + 2 * u.length := by
  have : (dbl u).length = 2 * u.length := by
    induction u with
    | nil => rfl
    | cons b u ih => simp [dbl] at ih ⊢; omega
  simp [pairOut, this]
  omega

theorem run_postM (p : Params) (o : List Bool) (s : St) (hs : InvSt p s) :
    (postM p).run (pairOut o (encSt s)) = PMF.pure (postN p s.2.1 o) := by
  rw [postM, run_fixM, cut]
  split_ifs with hl
  · rw [postF_pairOut]
  · congr 1
    unfold postN
    rw [if_neg]
    intro hc
    apply hl
    rw [length_pairOut, canon_length hc]
    have := length_encSt_le p s hs
    omega

/-! ### The preparation -/

/-- `t` coins give the position `val u mod q` with the law `expSampler q t`. -/
theorem bind_coins {X : Type} (t q : ℕ) (G : ℕ → PMF X) :
    (BitString.uniformList t).bind (fun u => G (SigabaNeo.Lattices.Algo.val u % q)) =
      (NumberKit.expSampler q t).bind G := by
  have hm : (BitString.uniformList t).map (fun u => SigabaNeo.Lattices.Algo.val u % q) =
      NumberKit.expSampler q t := by
    have h1 := DHM.DHImpl.map_coins t q (fun a => a)
    rw [h1]
    exact PMF.map_id _
  rw [← hm, PMF.bind_map]
  rfl

section Pre

variable (p : Params) (k t : ℕ)

/-- The initial simulation state from the public-key entries `ys`, the keys `xs`, `j` and `y`. -/
def stOf (ys xs : List (List Bool)) (j : ℕ) (y : List Bool) : St :=
  (advInput p (ys.set j y), j, xs, false)

/-- The data carried along the chain: `⟨y, 1^j⟩`. -/
def auxW (y : List Bool) (j : ℕ) : List Bool := encodeTuple [y, List.replicate j true]

/-- The sampling (`n ≥ 1`): the first `t` coins give `j`, the next `2vn` the keys; the initial
state of the chain. -/
def sampRF (y w : List Bool) : List Bool :=
  stW p k (auxW y (SigabaNeo.Lattices.Algo.val (w.take t) % (2 * p.msgLen)))
    (chunks p.len (2 * p.msgLen) (w.drop t)) []

/-- The fixed randomized machine of the sampling. -/
noncomputable def sampR : Machine := randM p.len (t + 2 * p.msgLen * p.len) (sampRF p k t) []

/-- From the final state of the chain to the encoded simulation state. -/
noncomputable def finRF (z : List Bool) : List Bool :=
  encSt (stOf p (decL ((decL ((decL z).getD 1 [])).getD 2 []))
    (decL ((decL ((decL z).getD 1 [])).getD 1 []))
    ((decL ((decL ((decL z).getD 1 [])).getD 0 [])).getD 1 []).length
    ((decL ((decL ((decL z).getD 1 [])).getD 0 [])).getD 0 []))

/-- The fixed machine of the end of the preparation. -/
noncomputable def finR : Machine := fixM (stBound p k) (finRF p) []

/-- **The preparation** (`n ≥ 1`): the sampling, `2v` calls of `G`, the simulation state. -/
noncomputable def preM (G : Machine) : Machine :=
  (sampR p k t).andThenLin (reps p k G (finR p k) (2 * p.msgLen))

/-- The preparation for `n = 0`: the keys and the public key are empty words. -/
def sampR0F (y w : List Bool) : List Bool :=
  encSt (stOf p (List.replicate (2 * p.msgLen) []) (List.replicate (2 * p.msgLen) [])
    (SigabaNeo.Lattices.Algo.val w % (2 * p.msgLen)) y)

/-- **The preparation for `n = 0`**: a fixed randomized machine. -/
noncomputable def preM0 : Machine := randM p.len t (sampR0F p) []

/-- The preparation. -/
noncomputable def preB (G : Machine) : Machine := if p.len = 0 then preM0 p t else preM p k t G

theorem good_auxW (y : List Bool) (hy : y.length = p.len) (hn : 0 < p.len) (j : ℕ)
    (hj : j < 2 * p.msgLen) (xs : List (List Bool)) (hxs : xs.length = 2 * p.msgLen)
    (hw : ∀ x ∈ xs, x.length = p.len) : Good p (auxW y j) xs := by
  refine ⟨by omega, hw, ?_⟩
  rw [auxW, PRFMAC.length_two, hy, List.length_replicate, auxBound]
  have hv : 1 ≤ p.msgLen := by omega
  nlinarith

theorem finRF_stW (aux : List Bool) (y : List Bool) (j : ℕ) (xs ys : List (List Bool))
    (h : aux = auxW y j) : finRF p (stW p k aux xs ys) = encSt (stOf p ys xs j y) := by
  subst h
  simp [finRF, stW, auxW, decL_encodeTuple]

variable (g : Impl IterOneWay.sig) (f : List Bool → List Bool)

/-- **The law of the preparation**: `j ← expSampler (2v) t`, `xs ←R ({0,1}^n)^{2v}`, the encoded
initial simulation state with the public key `xs.map f`. -/
theorem run_preB (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len) (hv : 0 < p.msgLen)
    (y : List Bool) (hy : y.length = p.len) :
    (preB p k t (g.machine IterOneWay.Alg.eval)).run y =
      (NumberKit.expSampler (2 * p.msgLen) t).bind fun j =>
        (uniformWords p.len (2 * p.msgLen)).map fun xs => encSt (stOf p (xs.map f) xs j y) := by
  unfold preB
  by_cases h0 : p.len = 0
  · have hf0 : f [] = [] := List.length_eq_zero_iff.mp (by rw [hfl [] (by simp [h0]), h0])
    rw [if_pos h0, preM0, run_randM _ _ (le_of_eq hy), h0, uniformWords_zero]
    have e : (fun w => sampR0F p y w) = (fun j => encSt (stOf p (List.replicate (2 * p.msgLen) [])
        (List.replicate (2 * p.msgLen) []) j y)) ∘ (fun w => SigabaNeo.Lattices.Algo.val w % (2 * p.msgLen)) := rfl
    rw [e, ← PMF.map_comp]
    rw [show (BitString.uniformList t).map (fun w => SigabaNeo.Lattices.Algo.val w % (2 * p.msgLen)) =
      NumberKit.expSampler (2 * p.msgLen) t by
        have h1 := DHM.DHImpl.map_coins t (2 * p.msgLen) (fun a => a)
        rw [h1]; exact PMF.map_id _]
    rw [← PMF.bind_pure_comp]
    congr 1
    funext j
    simp [List.map_replicate, hf0]
  · have hn : 0 < p.len := Nat.pos_of_ne_zero h0
    rw [if_neg h0, preM, Machine.run_andThenLin, sampR, run_randM _ _ (le_of_eq hy),
      BitString.uniformList_add, PMF.bind_map, PMF.bind_bind]
    rw [← bind_coins t (2 * p.msgLen)]
    apply Probability.PMF.bind_congr_on_support
    intro l hl
    have hlt := BitString.length_of_mem_support_uniformList hl
    simp only [Function.comp_apply, PMF.bind_map]
    have e : ∀ r, sampRF p k t y (l ++ r) =
        stW p k (auxW y (SigabaNeo.Lattices.Algo.val l % (2 * p.msgLen)))
          (chunks p.len (2 * p.msgLen) r) [] := by
      intro r
      simp [sampRF, List.take_left' hlt, List.drop_left' hlt]
    simp only [Function.comp_def, e]
    rw [show (fun r => (reps p k (g.machine IterOneWay.Alg.eval) (finR p k) (2 * p.msgLen)).run
        (stW p k (auxW y (SigabaNeo.Lattices.Algo.val l % (2 * p.msgLen)))
          (chunks p.len (2 * p.msgLen) r) [])) =
        (fun xs => (reps p k (g.machine IterOneWay.Alg.eval) (finR p k) (2 * p.msgLen)).run
          (stW p k (auxW y (SigabaNeo.Lattices.Algo.val l % (2 * p.msgLen))) xs [])) ∘
          chunks p.len (2 * p.msgLen) from rfl]
    rw [← PMF.bind_map, uniformList_chunks, ← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro xs hxs
    obtain ⟨hlen, hw⟩ := mem_support_uniformWords hxs
    have hj : SigabaNeo.Lattices.Algo.val l % (2 * p.msgLen) < 2 * p.msgLen :=
      Nat.mod_lt _ (by omega)
    have hG := good_auxW p y hy hn _ hj xs hlen hw
    have hr := run_reps p k g f hf hfl hn (finR p k) _ xs hG (2 * p.msgLen) 0 (by omega)
    simp only [List.take_zero, List.map_nil] at hr
    have hys : ∀ z ∈ xs.map f, z.length = p.len := by
      intro z hz; simp only [List.mem_map] at hz; obtain ⟨x, hx, rfl⟩ := hz; exact hfl x (hw x hx)
    rw [hr, finR, run_fixM_of_le _ _ (length_stW_le p k _ xs _ hG (by simp) hys),
      finRF_stW p k _ y _ xs _ rfl]
    rfl

end Pre

/-! ### The machine `B` -/

section Machine

variable (p : Params) (k t : ℕ) {c : ℕ → ℕ → ℕ → ℕ} (QK : QFetchKit c) (HK : HandlerKit p)

/-- The inlined simulation: `A'` (the inner fetch of `A`) against the joint oracle. -/
noncomputable def inlM (A : Machine 1) : Machine :=
  (QK.F 1 [] (advLen p) A).inlineOracleInit HK.H [] (stLen p) (HK.q₀ + HK.q₁ * 2) (ansBound p)

/-- **The machine `C`** (after the query): the preparation, the simulation, the
post-processing. -/
noncomputable def machC (G : Machine) (A : Machine 1) : Machine :=
  (preB p k t G).andThenLin ((inlM p QK HK A).andThenLin (postM p))

/-- The constant machine with the empty output. -/
noncomputable def emptyM : Machine := fixM 0 (fun _ => []) []

/-- **The machine `B`**: the query `1^1`, then `C` on the answer (`v ≥ 1`), or the empty output
(`v = 0`). -/
noncomputable def machB (G : Machine) (A : Machine 1) : Machine 1 :=
  if p.msgLen = 0 then QK.F 0 [true] p.len (emptyM)
  else QK.F 0 [true] p.len (machC p k t QK HK G A)

/-- The simulation and the post-processing on an initial state. -/
theorem run_inlPost (A : Machine 1) (f : List Bool → List Bool) (j : ℕ) (xs : List (List Bool))
    (y : List Bool) (hs : InvSt p (stOf p (xs.map f) xs j y)) :
    ((inlM p QK HK A).andThenLin (postM p)).run (encSt (stOf p (xs.map f) xs j y)) =
      (simRun p f j xs y A).map fun r => postN p j r.1 := by
  set a := advInput p ((xs.map f).set j y) with ha
  have hst : stOf p (xs.map f) xs j y = (a, j, xs, false) := rfl
  rw [Machine.run_andThenLin, inlM, Machine.run_inlineOracleInitP _ HK.H [] (jointO p) encSt
    (InvSt p) (stLen p) HK.q₀ HK.q₁ (ansBound p) (handlesP p HK _)
    (fun s hs => length_encSt_le p s hs) _ hs _ rfl]
  have hJ : jointO p (Fin.last 1, []) (stOf p (xs.map f) xs j y) =
      PMF.pure (a, stOf p (xs.map f) xs j y) := by
    rw [hst]
    simp [jointO]
  rw [QK.law 1 [] (advLen p) A St (jointO p) [] _ (by
      rw [hJ]; intro r hr; rw [PMF.mem_support_pure_iff] at hr; subst hr
      exact hs.adv), hJ, PMF.pure_bind, hst, runWith_jointO p A a j xs, PMF.map_comp,
    PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext r
  simp only [Function.comp_apply]
  rw [run_postM p r.1 (rel a j xs r.2) ⟨hs.adv, hs.pos, hs.keys, hs.words⟩]
  rfl

variable (g : Impl IterOneWay.sig) (f : List Bool → List Bool)

theorem length_set_words (xs : List (List Bool)) (j : ℕ) (y : List Bool)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len)
    (hw : ∀ x ∈ xs, x.length = p.len) (hy : y.length = p.len) :
    ∀ z ∈ (xs.map f).set j y, z.length = p.len := by
  intro z hz
  rcases List.mem_or_eq_of_mem_set hz with hz | rfl
  · simp only [List.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact hfl x (hw x hx)
  · exact hy

/-- **The law of `C`** on `y ∈ {0,1}^n` (`v ≥ 1`). -/
theorem run_machC (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len) (hv : 0 < p.msgLen)
    (A : Machine 1) (y : List Bool) (hy : y.length = p.len) :
    (machC p k t QK HK (g.machine IterOneWay.Alg.eval) A).run y =
      (NumberKit.expSampler (2 * p.msgLen) t).bind fun j =>
        (uniformWords p.len (2 * p.msgLen)).bind fun xs =>
          (simRun p f j xs y A).map fun r => postN p j r.1 := by
  rw [machC, Machine.run_andThenLin, run_preB p k t g f hf hfl hv y hy, PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro j hj
  have hj' := DHM.DHImpl.mem_support_expSampler (by omega) hj
  rw [PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro xs hxs
  obtain ⟨hlen, hw⟩ := mem_support_uniformWords hxs
  simp only [Function.comp_apply]
  refine run_inlPost p QK HK A f j xs y ⟨?_, hj', hlen, hw⟩
  rw [stOf, length_advInput p _ (by simp [hlen]) (length_set_words p f xs j y hfl hw hy)]

theorem postN_of_msgLen_zero (hv : p.msgLen = 0) (j : ℕ) (o : List Bool) : postN p j o = [] := by
  unfold postN post
  split_ifs
  · split
    · rename_i σ _
      split
      · rename_i ss hss
        have := decodeArgs_length hss
        rw [hv] at this
        rw [List.length_eq_zero_iff.1 this]
        simp
      · rfl
    · rfl
  · rfl

/-- **The reduction law of `B`.** -/
theorem reductionLawN_machB (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len) (A : Machine 1) :
    ReductionLawN p (owParams k p.len) g f (NumberKit.expSampler (2 * p.msgLen) t) A
      (machB p k t QK HK (g.machine IterOneWay.Alg.eval) A) := by
  unfold ReductionLawN ReductionLawP
  have hO : IterOneWay.iowOracle (owParams k p.len) g (Fin.last 0, [true]) none =
      (uniformWord p.len).map (fun x => (f x, some (f x))) := by
    have hI : IterOneWay.IsIndex (owParams k p.len) [true] := by
      simp [IterOneWay.IsIndex, unary, owParams]
    simp only [IterOneWay.iowOracle, if_pos hI]
    have e : (uniformWord (owParams k p.len).len).bind (fun x => IterOneWay.iter (owParams k p.len) g
        [true].length x) = (uniformWord p.len).bind (fun x => PMF.pure (f x)) := by
      apply Probability.PMF.bind_congr_on_support
      intro x hx
      have hxl := BitString.length_of_mem_support_uniformList hx
      rw [List.length_singleton, IterOneWay.iter_one]
      exact hf x hxl
    rw [e, show ((uniformWord p.len).bind fun x => PMF.pure (f x)) = (uniformWord p.len).map f from
      PMF.bind_pure_comp f _, PMF.map_comp]
    rfl
  have hB : ∀ r ∈ (IterOneWay.iowOracle (owParams k p.len) g (Fin.last 0, [true]) none).support,
      r.1.length ≤ p.len := by
    rw [hO]
    intro r hr
    rw [PMF.mem_support_map_iff] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    exact le_of_eq (hfl x (BitString.length_of_mem_support_uniformList hx))
  unfold machB
  split_ifs with hv
  · rw [QK.law 0 [true] p.len _ _ _ _ _ hB, hO, PMF.bind_map]
    have hC : ∀ x, (Function.comp (fun r => emptyM.runWith (fun q =>
        IterOneWay.iowOracle (owParams k p.len) g (q.1.castSucc, q.2)) r.1 r.2)
        (fun x => (f x, some (f x)))) x = PMF.pure ([], some (f x)) := by
      intro x
      simp only [Function.comp_apply]
      rw [runWith_closed, emptyM, run_fixM, PMF.pure_map]
      simp [cut]
    rw [Probability.PMF.bind_congr_on_support _ _ _ (fun x _ => hC x)]
    have hR : ∀ j, redJP (postN p) p f A j =
        (uniformWord p.len).bind (fun x => PMF.pure ([], some (f x))) := by
      intro j
      unfold redJP
      rw [hv, Nat.mul_zero, uniformWords, PMF.pure_bind]
      congr 1
      funext x
      rw [show (fun r : List Bool × Log => (postN p j r.1, some (f x))) =
        fun _ => ([], some (f x)) from funext fun r => by rw [postN_of_msgLen_zero p hv]]
      exact PMF.map_const _ _
    rw [show redJP (postN p) p f A = fun _ => (uniformWord p.len).bind
      (fun x => PMF.pure ([], some (f x))) from funext hR, PMF.bind_const]
  · have hv' : 0 < p.msgLen := Nat.pos_of_ne_zero hv
    rw [QK.law 0 [true] p.len _ _ _ _ _ hB, hO, PMF.bind_map]
    have hC : ∀ x ∈ (uniformWord p.len).support,
        (Function.comp (fun r => (machC p k t QK HK (g.machine IterOneWay.Alg.eval) A).runWith
          (fun q => IterOneWay.iowOracle (owParams k p.len) g (q.1.castSucc, q.2)) r.1 r.2)
          (fun x => (f x, some (f x)))) x =
        (NumberKit.expSampler (2 * p.msgLen) t).bind fun j =>
          (uniformWords p.len (2 * p.msgLen)).bind fun xs =>
            (simRun p f j xs (f x) A).map fun r => (postN p j r.1, some (f x)) := by
      intro x hx
      have hxl := BitString.length_of_mem_support_uniformList hx
      simp only [Function.comp_apply]
      rw [runWith_closed, run_machC p k t QK HK g f hf hfl hv' A (f x) (hfl x hxl), PMF.map_bind]
      congr 1
      funext j
      rw [PMF.map_bind]
      congr 1
      funext xs
      rw [PMF.map_comp]
      rfl
    rw [Probability.PMF.bind_congr_on_support _ _ _ hC, PMF.bind_comm]
    congr 1
    funext j
    unfold redJP
    rw [PMF.bind_comm]

/-! ### Cost -/

/-- The cost factor of the preparation, per unit of `cost(G)^{2v}`. -/
noncomputable def preC : ℕ :=
  500000 * (sampR p k t).cost * ((500000 * blockK p k) ^ (2 * p.msgLen) * (finR p k).cost) +
    (preM0 p t).cost

theorem cost_preB_le (G : Machine) : (preB p k t G).cost ≤ preC p k t * G.cost ^ (2 * p.msgLen) := by
  have hX : 1 ≤ G.cost ^ (2 * p.msgLen) := Nat.one_le_pow _ _ G.one_le_cost
  unfold preB preC
  split_ifs
  · nlinarith [Nat.zero_le (500000 * (sampR p k t).cost * ((500000 * blockK p k) ^ (2 * p.msgLen) *
      (finR p k).cost))]
  · have h1 := Machine.cost_andThenLin_le_mul (sampR p k t) (reps p k G (finR p k) (2 * p.msgLen))
    have h2 := cost_reps_le p k G (finR p k) (2 * p.msgLen)
    rw [preM]
    calc _ ≤ 500000 * (sampR p k t).cost * (reps p k G (finR p k) (2 * p.msgLen)).cost := h1
      _ ≤ 500000 * (sampR p k t).cost *
          ((500000 * blockK p k) ^ (2 * p.msgLen) * G.cost ^ (2 * p.msgLen) * (finR p k).cost) := by
        gcongr
      _ = 500000 * (sampR p k t).cost * ((500000 * blockK p k) ^ (2 * p.msgLen) *
          (finR p k).cost) * G.cost ^ (2 * p.msgLen) := by ring
      _ ≤ _ := by nlinarith

/-- **The cost factor of the reduction**: depends only on `p, k, t` and the kits. -/
noncomputable def redF (c : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  if p.msgLen = 0 then c 0 1 p.len * (emptyM).cost
  else c 0 1 p.len * (500000 * preC p k t * (500000 *
    (initFactorP HK.H HK.q₀ HK.q₁ (ansBound p) 0 (stLen p) * c 1 0 (advLen p)) * (postM p).cost))

/-- **The cost of `B`**: `≤ redF · cost(G)^{2v} · cost A`. -/
theorem cost_machB_le (G : Machine) (A : Machine 1) :
    (machB p k t QK HK G A).cost ≤ redF p k t HK c * G.cost ^ (2 * p.msgLen) * A.cost := by
  have hX : 1 ≤ G.cost ^ (2 * p.msgLen) := Nat.one_le_pow _ _ G.one_le_cost
  have hA := A.one_le_cost
  unfold machB redF
  split_ifs with hv
  · have h1 := QK.cost_le 0 [true] p.len emptyM
    simp only [List.length_singleton] at h1
    calc _ ≤ c 0 1 p.len * emptyM.cost := h1
      _ = c 0 1 p.len * emptyM.cost * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  · have h1 := QK.cost_le 0 [true] p.len (machC p k t QK HK G A)
    simp only [List.length_singleton] at h1
    have h2 := Machine.cost_andThenLin_le_mul (preB p k t G)
      ((inlM p QK HK A).andThenLin (postM p))
    have h3 := Machine.cost_andThenLin_le_mul (inlM p QK HK A) (postM p)
    have h4 := Machine.cost_inlineOracleInitP_le (QK.F 1 [] (advLen p) A) HK.H [] (stLen p)
      HK.q₀ HK.q₁ (ansBound p)
    have h5 := QK.cost_le 1 [] (advLen p) A
    simp only [List.length_nil] at h4 h5
    have h6 := cost_preB_le p k t G
    rw [machC] at h1
    have hi : (inlM p QK HK A).cost ≤
        initFactorP HK.H HK.q₀ HK.q₁ (ansBound p) 0 (stLen p) * (c 1 0 (advLen p) * A.cost) :=
      h4.trans (Nat.mul_le_mul_left _ h5)
    calc _ ≤ c 0 1 p.len * ((preB p k t G).andThenLin
          ((inlM p QK HK A).andThenLin (postM p))).cost := h1
      _ ≤ c 0 1 p.len * (500000 * (preC p k t * G.cost ^ (2 * p.msgLen)) *
          (500000 * (initFactorP HK.H HK.q₀ HK.q₁ (ansBound p) 0 (stLen p) *
            (c 1 0 (advLen p) * A.cost)) * (postM p).cost)) := by
        gcongr
        exact h2.trans (by gcongr; exact h3.trans (by gcongr))
      _ = _ := by ring

end Machine

/-- **The reduction of Theorem 14.1 from the kits**: the statement of
`Foundations.Lamport.reduction_exists_poly`. -/
theorem reduction_of_kits {c : ℕ → ℕ → ℕ → ℕ} (QK : QFetchKit c) (HK : ∀ p, HandlerKit p)
    (p : Params) (k t : ℕ) :
    ∃ F : ℕ, ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
      Computes (owParams k p.len) g f →
      (∀ x : List Bool, x.length = p.len → (f x).length = p.len) →
      ∀ A : Machine 1, ∃ B : Machine 1,
        ReductionLawN p (owParams k p.len) g f (NumberKit.expSampler (2 * p.msgLen) t) A B ∧
        B.cost ≤ F * IterOneWay.cost g ^ (2 * p.msgLen) * A.cost :=
  ⟨redF p k t (HK p) c, fun g f hf hfl A =>
    ⟨machB p k t QK (HK p) (g.machine IterOneWay.Alg.eval) A,
      reductionLawN_machB p k t QK (HK p) g f hf hfl A,
      cost_machB_le p k t QK (HK p) (g.machine IterOneWay.Alg.eval) A⟩⟩

end Foundations.LamportR
