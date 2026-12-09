import Definitions.Def_Foundations_Impl_CTR
import Definitions.Def_Foundations_Impl_PRPSwitch
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-!
# CBC mode with a random IV: the laws, the typed program and the fresh-sampling lemmas

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 5.4.3 (pp. 194–199): for
a block cipher `E = (E, D)` over `(K, X)`, `X = {0,1}^n`, `N = 2^n`, and `ℓ ≥ 1`, the cipher
`E' = (E', D')` over `(K, X^{≤ℓ}, X^{≤ℓ+1} \ X^0)` is

  `E'(k, m) := c[0] ←R X, c[j + 1] ← E(k, c[j] ⊕ m[j]) (j < v = |m|), output c`,
  `D'(k, c) := m[j] ← D(k, c[j + 1]) ⊕ c[j] (j < |c| − 1)`.

This file holds the word-level laws of `E'` and `D'` (`encLaw`, `decLaw`), their typed form as an
oracle program querying the block function (`qprog`), and the fresh-sampling facts used by the
security proof in `Def_Foundations_Impl_CBC_Bound` (Theorem 5.4).

**Spaces.** Blocks are words of `n` bits (typed: `Fin n → Bool`, xor is `+`). A message of `v`
blocks is the word of `v · n` bits concatenating its blocks; the ciphertext `c[0], …, c[v]` is the
word of `(v + 1) · n` bits concatenating its blocks (`cw`).

**The laws.** For `g = E(k, ·)` and `gInv = D(k, ·)` on words:
`encLaw n g m = c₀ ←R {0,1}^n; c₀ ‖ chainW g c₀ [m[0], …, m[v−1]]`, where
`chainW g c (m :: ms) = c' ‖ chainW g c' ms` with `c' = g(m ⊕ c)`, and
`decLaw n gInv x c = decChain gInv x [c[0], …]` with `decChain gInv x (y :: ys) = (gInv y ⊕ x) ‖ …`.

## Main results

* `runWith_roF_qprog`: against a fixed function `h`, the typed program answers as `encLaw` with
  `g = h` on words (`cpaOracle_applyFun`).
* `runWith_freshF_chainQ`: against fresh uniform answers the chain draws `v` uniform blocks, and
  the repetition flag is `cbcFlag`.
* `badChain_le`: the inputs `c[j] ⊕ m[j]` of a chain with uniform `c[0], …, c[v−1]` repeat a table
  entry or each other with probability at most `v (t + v) / 2^n` (`t` the table size; the chain
  collision bound of cslib-frontier's block-cipher modes, reproved here for `Fin n → Bool`).
-/

namespace Foundations.CBC

open SigabaNeo Cslib OTP
open scoped ENNReal

/-- Blocks of `n` bits. -/
abbrev Blk (n : ℕ) : Type := Fin n → Bool

/-! ### Word-level laws -/

/-- The first `v` chunks of `n` bits of a word. -/
def chunks (n : ℕ) : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | v + 1, w => w.take n :: chunks n v (w.drop n)

theorem length_chunks (n : ℕ) : ∀ (v : ℕ) (w : List Bool), (chunks n v w).length = v
  | 0, _ => rfl
  | v + 1, w => by simp [chunks, length_chunks n v]

theorem length_of_mem_chunks (n : ℕ) : ∀ (v : ℕ) (w : List Bool), v * n ≤ w.length →
    ∀ x ∈ chunks n v w, x.length = n
  | 0, _, _, x, hx => by simp [chunks] at hx
  | v + 1, w, hw, x, hx => by
    simp only [chunks, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp only [List.length_take]; rw [Nat.succ_mul] at hw; omega
    · refine length_of_mem_chunks n v (w.drop n) ?_ x hx
      simp only [List.length_drop]; rw [Nat.succ_mul] at hw; omega

/-- The CBC chain on words: from the block `c`, each message block `m` gives `c' = g(m ⊕ c)`, and
the output is the concatenation of the `c'`. -/
noncomputable def chainW (g : List Bool → PMF (List Bool)) : List Bool → List (List Bool) →
    PMF (List Bool)
  | _, [] => PMF.pure []
  | c, m :: ms => (g (xorWord m c)).bind fun c' => (chainW g c' ms).map (c' ++ ·)

/-- **CBC encryption** with `g = E(k, ·)`: `c₀ ←R {0,1}^n` and the ciphertext
`c₀ ‖ c₁ ‖ … ‖ c_v` with `c_{j+1} = g(m[j] ⊕ c_j)`. -/
noncomputable def encLaw (n : ℕ) (g : List Bool → PMF (List Bool)) (msg : List Bool) :
    PMF (List Bool) :=
  (uniformWord n).bind fun c₀ => (chainW g c₀ (chunks n (CTR.blocks n msg) msg)).map (c₀ ++ ·)

/-- The CBC decryption chain: from the block `x`, each ciphertext block `y` gives the message block
`gInv(y) ⊕ x`, and `y` becomes the next `x`. -/
noncomputable def decChain (gInv : List Bool → PMF (List Bool)) : List Bool → List (List Bool) →
    PMF (List Bool)
  | _, [] => PMF.pure []
  | x, y :: ys => (gInv y).bind fun z => (decChain gInv y ys).map (xorWord z x ++ ·)

/-- **CBC decryption** of the ciphertext `x ‖ c` (`x` the IV) with `gInv = D(k, ·)`. -/
noncomputable def decLaw (n : ℕ) (gInv : List Bool → PMF (List Bool)) (x c : List Bool) :
    PMF (List Bool) :=
  decChain gInv x (chunks n (CTR.blocks n c) c)

/-! ### The typed program -/

/-- The message blocks, as typed blocks. -/
def toBlocks (n : ℕ) (msg : List Bool) : List (Blk n) :=
  (chunks n (CTR.blocks n msg) msg).map (PRF.wordFun n)

theorem length_toBlocks (n : ℕ) (msg : List Bool) : (toBlocks n msg).length = CTR.blocks n msg := by
  simp [toBlocks, length_chunks]

/-- The CBC chain as an oracle program querying the block function at `c + m`. -/
def chainQ {n : ℕ} : Blk n → List (Blk n) → ProbOracleComp (fun _ : Blk n => Blk n) (List (Blk n))
  | _, [] => pure []
  | c, m :: ms => ProbOracleComp.query (spec := fun _ : Blk n => Blk n) (c + m) >>= fun u =>
      (u :: ·) <$> chainQ u ms

/-- The ciphertext word of the IV `iv` and the blocks `us`. -/
def cw {n : ℕ} (iv : Blk n) (us : List (Blk n)) : List Bool :=
  PRF.funWord iv ++ us.flatMap PRF.funWord

/-- The challenger's answer to the query `q` of Experiment `b`, as a program querying the block
function. -/
noncomputable def qprog (p : Cipher.Params) (n : ℕ) (b : Bool) (q : Fin 1 × List Bool) :
    ProbOracleComp (fun _ : Blk n => Blk n) (List Bool) :=
  match CPACipher.lorPair p b q.2 with
  | none => pure []
  | some msg => ProbOracleComp.sample (ProbComp.uniform (Blk n)) >>= fun iv =>
      cw iv <$> chainQ iv (toBlocks n msg)

/-- The chain of a fixed function. -/
def chainList {n : ℕ} (h : Blk n → Blk n) : Blk n → List (Blk n) → List (Blk n)
  | _, [] => []
  | c, m :: ms => h (c + m) :: chainList h (h (c + m)) ms

theorem runWith_roF_chainQ {n : ℕ} (h : Blk n → Blk n) : ∀ (ms : List (Blk n)) (c : Blk n)
    (u : Unit), ProbOracleComp.runWith (CTR.roF h) (chainQ c ms) u = PMF.pure (chainList h c ms, u)
  | [], c, u => by simp [chainQ, chainList]
  | m :: ms, c, u => by
    simp only [chainQ, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_map, CTR.roF, PMF.pure_map, PMF.pure_bind]
    rw [runWith_roF_chainQ h ms]
    simp [chainList]

theorem wordFun_xorWord_funWord {n : ℕ} (m : List Bool) (hm : m.length = n) (c : Blk n) :
    PRF.wordFun n (xorWord m (PRF.funWord c)) = c + PRF.wordFun n m := by
  subst hm
  funext i
  simp only [PRF.wordFun, Pi.add_apply]
  have hi : (i : ℕ) < (xorWord m (PRF.funWord c)).length := by simp
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ i.isLt]
  have key : ∀ (a b : List Bool) (j : ℕ) (hj : j < (xorWord a b).length),
      (xorWord a b)[j] = xor (a[j]'(by simpa using hj)) (b.getD j false) := by
    intro a
    induction a with
    | nil => intro b j hj; simp at hj
    | cons x xs ih =>
      intro b j hj
      cases j with
      | zero => cases b <;> simp
      | succ j =>
        simp only [xorWord_cons, List.getElem_cons_succ]
        rw [ih b.tail j (by simpa using hj)]
        cases b <;> simp
  rw [key]
  simp only [PRF.funWord, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [Bool.xor_comm]
  cases c i <;> cases m[(i : ℕ)] <;> rfl

theorem chainW_applyFun {n : ℕ} (h : Blk n → Blk n) : ∀ (ms : List (List Bool)) (c : Blk n),
    (∀ m ∈ ms, m.length = n) →
    chainW (PRF.applyFun h) (PRF.funWord c) ms =
      PMF.pure ((chainList h c (ms.map (PRF.wordFun n))).flatMap PRF.funWord)
  | [], c, _ => by simp [chainW, chainList]
  | m :: ms, c, hms => by
    have hm := hms m List.mem_cons_self
    rw [chainW, PRF.applyFun, PMF.pure_bind, wordFun_xorWord_funWord m hm c,
      chainW_applyFun h ms _ fun x hx => hms x (List.mem_cons_of_mem _ hx)]
    simp [chainList]

/-- With a fixed function `h`, the CBC challenger is the program `qprog` run against `h`. -/
theorem cpaOracle_applyFun (p : Cipher.Params) (n : ℕ) (b : Bool) (h : Blk n → Blk n)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → CTR.blocks n msg * n = msg.length)
    (q : Fin 1 × List Bool) (u : Unit) :
    CPACipher.cpaOracle p (encLaw n (PRF.applyFun h)) b q u =
      ProbOracleComp.runWith (CTR.roF h) (qprog p n b q) u := by
  unfold CPACipher.cpaOracle qprog
  rcases hq : CPACipher.lorPair p b q.2 with _ | msg
  · simp
  · simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_map,
      ProbComp.eval_uniform]
    rw [encLaw, uniformWord, BitString.uniformList, PMF.bind_map, PMF.map_bind]
    congr 1
    funext x
    have hl : CTR.blocks n msg * n ≤ msg.length := le_of_eq (hmsg msg (CTR.isMsg_of_lorPair hq))
    rw [Function.comp_apply, show List.ofFn x = PRF.funWord x from rfl,
      chainW_applyFun h _ x (length_of_mem_chunks n _ msg hl), runWith_roF_chainQ]
    simp [cw, toBlocks]

/-! ### Fresh sampling of the chain -/

/-- **Fresh answers** with a repetition flag: every query draws a fresh uniform block, records it,
and raises the flag if the query point is already in the table. -/
noncomputable def freshF {n : ℕ} (x : Blk n) :
    StateT (List (Blk n × Blk n) × Bool) PMF (Blk n) := fun s =>
  (Probability.PMF.uniformOfFintype (Blk n)).map fun u =>
    (u, ((x, u) :: s.1, s.2 || decide (x ∈ s.1.map Prod.fst)))

/-- **Lazy answers** (the "faithful gnome"): a recorded query point returns its recorded block and
raises the flag; a new point draws a uniform block. -/
noncomputable def lazyF {n : ℕ} (x : Blk n) :
    StateT (List (Blk n × Blk n) × Bool) PMF (Blk n) := fun s =>
  match s.1.lookup x with
  | some y => PMF.pure (y, (s.1, true))
  | none => (Probability.PMF.uniformOfFintype (Blk n)).map fun u => (u, ((x, u) :: s.1, s.2))

/-- The table after a chain with fresh blocks `us` from `x` along the message blocks. -/
def cbcCache {n : ℕ} : List (Blk n × Blk n) → Blk n → List (Blk n) → List (Blk n) →
    List (Blk n × Blk n)
  | c, x, m :: ms, u :: us => cbcCache ((x + m, u) :: c) u ms us
  | c, _, _, _ => c

/-- Whether a chain with fresh blocks `us` from `x` queries a recorded point. -/
def cbcFlag {n : ℕ} : List (Blk n × Blk n) → Blk n → List (Blk n) → List (Blk n) → Bool
  | c, x, m :: ms, u :: us => decide (x + m ∈ c.map Prod.fst) || cbcFlag ((x + m, u) :: c) u ms us
  | _, _, _, _ => false

theorem length_cbcCache {n : ℕ} : ∀ (c : List (Blk n × Blk n)) (x : Blk n) (ms us : List (Blk n)),
    us.length = ms.length → (cbcCache c x ms us).length = c.length + ms.length
  | c, x, [], [], _ => by simp [cbcCache]
  | c, x, m :: ms, u :: us, h => by
    rw [cbcCache, length_cbcCache _ u ms us (by simpa using h)]
    simp; omega
  | _, _, [], _ :: _, h => by simp at h
  | _, _, _ :: _, [], h => by simp at h

theorem runWith_freshF_chainQ {n : ℕ} : ∀ (ms : List (Blk n)) (x : Blk n)
    (s : List (Blk n × Blk n) × Bool),
    ProbOracleComp.runWith freshF (chainQ x ms) s =
      (CTR.blocksU n ms.length).map fun us =>
        (us, (cbcCache s.1 x ms us, s.2 || cbcFlag s.1 x ms us))
  | [], x, s => by simp [chainQ, CTR.blocksU, cbcCache, cbcFlag]
  | m :: ms, x, s => by
    simp only [chainQ, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_map, freshF, List.length_cons, CTR.blocksU]
    rw [PMF.bind_map, PMF.map_bind]
    congr 1
    funext u
    simp only [Function.comp_apply]
    rw [runWith_freshF_chainQ ms u, PMF.map_comp, PMF.map_comp]
    congr 1
    funext us
    simp [cbcCache, cbcFlag, Bool.or_assoc]

/-! ### The chain collision bound -/

/-- Every input `c + m` of the chain is new (not in `ks` nor an earlier input). -/
def goodChain {n : ℕ} : List (Blk n) → Blk n → List (Blk n) → List (Blk n) → Prop
  | _, _, [], _ => True
  | ks, c, m :: ms, u :: us => (c + m) ∉ ks ∧ goodChain ((c + m) :: ks) u ms us
  | ks, c, m :: ms, [] => (c + m) ∉ ks ∧ goodChain ((c + m) :: ks) 0 ms []

theorem not_goodChain_of_cbcFlag {n : ℕ} : ∀ (c : List (Blk n × Blk n)) (x : Blk n)
    (ms us : List (Blk n)), us.length = ms.length → cbcFlag c x ms us = true →
    ¬ goodChain (c.map Prod.fst) x ms us
  | c, x, m :: ms, u :: us, hl, h => by
    simp only [cbcFlag, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [goodChain, not_and_or, not_not]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (not_goodChain_of_cbcFlag ((x + m, u) :: c) u ms us (by simpa using hl) h)
  | _, _, [], _, _, h => by simp [cbcFlag] at h
  | _, _, _ :: _, [], _, h => by simp [cbcFlag] at h

/-- The uniform block `iv` satisfies `iv + m ∈ ks` with probability at most `|ks| / 2^n`. -/
theorem uniform_add_mem_le {n : ℕ} (ks : List (Blk n)) (m : Blk n) :
    (Probability.PMF.uniformOfFintype (Blk n)).toOuterMeasure {iv | iv + m ∈ ks} ≤
      (ks.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have h := CTR.uniform_mem_le n (ks.map (· + m))
  rw [List.length_map] at h
  refine le_trans (MeasureTheory.measure_mono fun iv hiv => ?_) h
  simp only [Set.mem_ofPred_eq, List.mem_map] at hiv ⊢
  exact ⟨iv + m, hiv, BitString.add_cancel_right iv m⟩

/-- **The chain collision bound**: with `iv` and `v` blocks uniform and independent, some input of
the chain repeats an entry of `ks` or an earlier input with probability at most
`v (|ks| + v) / 2^n`. -/
theorem badChain_le {n : ℕ} : ∀ (ms ks : List (Blk n)),
    ((Probability.PMF.uniformOfFintype (Blk n)).bind fun iv =>
      (CTR.blocksU n ms.length).map (iv, ·)).toOuterMeasure
      {p : Blk n × List (Blk n) | ¬ goodChain ks p.1 ms p.2} ≤
    ((ms.length * (ks.length + ms.length) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹
  | [], ks => by
    simp only [goodChain, not_true_eq_false, Set.ofPred_false, MeasureTheory.measure_empty]
    exact zero_le
  | m :: ms, ks => by
    classical
    rw [List.length_cons]
    set C : ℝ≥0∞ := ((ms.length * (ks.length + 1 + ms.length) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹
    refine le_trans (Probability.PMF.toOuterMeasure_bind_le_add _ _ {iv | iv + m ∈ ks} _ C
      fun iv _ hiv => ?_) ?_
    · rw [CTR.blocksU, PMF.map_bind]
      have hih := badChain_le ms ((iv + m) :: ks)
      have hle :
          ((Probability.PMF.uniformOfFintype (Blk n)).bind fun u =>
            ((CTR.blocksU n ms.length).map (u :: ·)).map (iv, ·)).toOuterMeasure
            {p : Blk n × List (Blk n) | ¬ goodChain ks p.1 (m :: ms) p.2} ≤
          ((Probability.PMF.uniformOfFintype (Blk n)).bind fun u =>
            (CTR.blocksU n ms.length).map (u, ·)).toOuterMeasure
            {p : Blk n × List (Blk n) | ¬ goodChain ((iv + m) :: ks) p.1 ms p.2} := by
        rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
        refine tsum_le_tsum fun u => mul_le_mul_of_nonneg_left ?_ zero_le
        rw [PMF.map_comp, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
        refine MeasureTheory.measure_mono fun us hus => ?_
        simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, goodChain] at hus ⊢
        exact fun h => hus ⟨hiv, h⟩
      refine hle.trans (le_of_le_of_eq hih ?_)
      simp only [C, List.length_cons]
    · calc (Probability.PMF.uniformOfFintype (Blk n)).toOuterMeasure {iv | iv + m ∈ ks} + C
          ≤ (ks.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ + C := add_le_add (uniform_add_mem_le ks m) le_rfl
        _ ≤ ((ms.length + 1) * (ks.length + (ms.length + 1)) : ℕ) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
            simp only [C, ← add_mul]
            gcongr
            norm_cast
            nlinarith

end Foundations.CBC
