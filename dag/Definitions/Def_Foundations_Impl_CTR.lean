import Definitions.Def_Foundations_Impl_PRFMAC
import Definitions.Def_Foundations_Impl_StreamCipher
import Definitions.Def_Foundations_CPACipher
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds

/-!
# Randomized counter mode: Boneh–Shoup Theorem 5.3

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 5.4.2 (pp. 189–193): for
a PRF `F` defined over `(K, X, Y)` with `X = {0, …, N − 1}` and `Y = {0,1}^m`, and `ℓ ≥ 1`, the
cipher `E = (E, D)` over `(K, Y^{≤ℓ}, X × Y^{≤ℓ})` is

  `E(k, m) := x ←R X, c[j] ← F(k, x + j mod N) ⊕ m[j] (j < v = |m|), output (x, c)`,
  `D(k, (x, c)) := m[j] ← F(k, x + j mod N) ⊕ c[j] (j < |c|)`.

**Theorem 5.3** (p. 191): if `F` is a secure PRF and `N` is super-poly, `E` is CPA secure; for every
CPA adversary `A` making at most `Q` queries there is an elementary wrapper `B` with
`CPAadv[A, E] ≤ 2Q²ℓ/N + 2 · PRFadv[B, F]` (5.14).

This file proves the theorem for the primitives `Foundations.PRF` (`Def_Foundations_PRF`) and
`Foundations.CPACipher` (`Def_Foundations_CPACipher`), for **any** cipher implementation whose
algorithms have the laws of counter mode (`IsCTRImpl`) and **any** PRF adversaries with the law of
the book's `B` (`ReductionLaw`). The explicit machines are open theorem nodes (see "Open parts").

**Spaces and parameters.** `X = {0,1}^n` (`blockLen`), read as the numbers `0, …, 2^n − 1` (least
significant bit first, cslib-frontier's `BitString.equivFin`), so `N = 2^n` and `x + j` is
`ctr n x j`; `Y = {0,1}^m` (`outLen`). `params λ κ m ℓ`: keys of `κ` bits (the PRF's keys),
messages `Y^{≤ℓ}`, i.e. the words of `j · m` bits for `j ≤ ℓ` (`isMsg_params`; a message of
`v` blocks is the concatenation of its blocks); `prfParams λ' κ n m` for `F`. A ciphertext
`(x, c)` is the word `encodeTuple [x, c]`.

**The laws** (`encLaw`, `decLaw`): for `g = F(k, ·)`, `padW n g x 0 v = g(x) ‖ g(x + 1) ‖ … ‖
g(x + v − 1)`, `E(k, m) = x ←R {0,1}^n; (x, m ⊕ padW … (|m|/m))` and `D(k, (x, c)) = c ⊕ padW …`.

## Main results

* `idealRun_eq_lazy` (**Games 1 = 2**, the "faithful gnome"): running any oracle program against
  the counter-mode challenger of `f ←R Funs[{0,1}^n, {0,1}^m]` is running it against the lazy
  challenger `lazyO`, whose table is cslib-frontier's `memoize`. Proof: the challenger is the
  program `qprog` (draw `x`, query `f` at `x, …, x + v − 1`) substituted into the adversary
  (`ProbOracleComp.simulate`), and `RandomOracle.interpret_prob_eq_memoize` replaces the up-front
  `f` by the lazily sampled table.
* `identicalUntilBad` (**Games 2 and 3 identical until a hit**): the lazy challenger and the fresh
  challenger `freshO` (fresh uniform pad blocks) agree until a counter block hits the table
  (`memo_noHit`; within one query the counters are distinct since `v ≤ ℓ ≤ 2^n`, `ctr_ne`).
* `fresh_bad_le` (**the overlap bound (5.20)**): against the fresh challenger, a program making
  at most `Q` queries hits the table with probability at most `C(Q, 2) · (2ℓ − 1)/2^n`. The table
  is covered by the intervals of the recorded IVs (`Inv`), an overlap of `x, …, x + v − 1` with
  `x', …, x' + ℓ − 1` puts `x` among `2ℓ − 1` values (`eq_ctr_of_ctr_eq`, `targets`), and
  cslib-frontier's `toOuterMeasure_bad_choose_two_le` sums `i · (2ℓ − 1)/2^n` over the queries.
* `freshO_map`, `freshK_indep` (**Game 3 does not depend on `b`**): seen through the keys of its
  table, the fresh challenger answers `(x, c)` with `c` uniform of the message's length — the
  variable-length one-time pad `StreamCipher.uniformWord_bind_xorWord` over `OTP.xorWord`, with
  `blocksU_map_flat` (the bits of `v` uniform blocks are uniform).
* `game1_diff_le`: hence a program with at most `Q` queries distinguishes the two experiments
  against a random function with advantage at most `2 · C(Q, 2) · (2ℓ − 1)/2^n ≤ 2Q²ℓ/N`.
* `outputsOne_real`, `outputsOne_ideal`: a PRF adversary with the reduction law outputs `1` in
  Experiment `0` (resp. `1`) of Attack Game 4.2 as often as `A` in Experiment `b` of Attack Game
  5.2 against `E` (resp. against counter mode over a random function).
* **`cpaAdv_le`** (**(5.14)**): `CPAadv[A, E] ≤ PRFadv[B₀, F] + PRFadv[B₁, F] +
  2 · C(T, 2) · (2ℓ − 1)/2^n` with `T = A.time`, for every implementation with the laws of counter
  mode of a well-formed deterministic `F`, as soon as `ℓ ≤ 2^n`.
* **`cpaSecure_of_reduction`**, `secure_params` (**Theorem 5.3 in bits**): if `F` is well formed,
  deterministic and secure with `λ'` bits, and every `A` has wrappers `B₀, B₁` with the reduction
  law and `cost B_b ≤ R · cost A`, then `E` is CPA secure with `λ` bits as soon as
  `2^(λ + 4) · R ≤ 2^λ'` and `2^(4λ + 15) · ℓ² ≤ 2^(2n)`.
* `correct_of_isCTRImpl`, `correct_params`: an implementation with the laws of counter mode of a
  well-formed deterministic PRF is correct.

## The bound in bits (honest losses)

With `c = cost A`, `d = CPAadv`, `a_b = PRFadv[B_b, F]` and `s = 2 · C(T, 2) · (2ℓ − 1)/2^n`:
`d ≤ |a₀| + |a₁| + s`, so `d² ≤ 3 (a₀² + a₁² + s²)` and it suffices that `9 · 2^λ · a_b² ≤ c` and
`9 · 2^λ · s² ≤ c`. The first follows from `2^λ' a_b² ≤ cost B_b ≤ R c` and `2^(λ+4) R ≤ 2^λ'`.
For the second, if `c ≥ 9 · 2^λ` then `2^λ d² ≤ 2^λ ≤ c` directly (`|d| ≤ 1`); otherwise
`T ≤ c`, `s ≤ 2c²ℓ/2^n`, and `9 · 2^λ · 4c⁴ℓ²/2^(2n) ≤ c` since
`36 · 2^λ · c³ · ℓ² < 36 · 729 · 2^(4λ) ℓ² ≤ 2^(4λ + 15) ℓ² ≤ 2^(2n)`.
So `E` has `min(λ' − 4 − ⌈log₂ R⌉, ⌊(2n − 2 log₂ ℓ − 15)/4⌋)` bits. The second term is the
birthday bound in the squared-advantage measure of `IndistBits`: an adversary of cost `c` making
`c` queries of `ℓ` blocks has overlap advantage about `c²ℓ/2^n`, and `2^λ (c²ℓ/2^n)² ≤ c` for all
`c` forces `λ ≲ n/2 − log₂ ℓ/2` up to constants; the first is the PRF's bits minus the
reduction's cost factor and the factor `16` of the three-term square.

## Modelling choices

* The book's `Q` is not a parameter: the clock bounds the number of queries
  (`Turing.MultiTapePTM.query_bounds_runOracle`), so `Q ≤ A.time ≤ cost A`. The bound
  `2 · C(Q, 2) · (2ℓ − 1)/N` is the book's (5.20) doubled, and at most the book's `2Q²ℓ/N`.
* The book's `B` picks the bit `b` at random (giving `2 · PRFadv[B, F]`); here there are two
  wrappers `B₀, B₁` with a fixed bit (as in `Def_Foundations_Impl_StreamCipher`), giving
  `PRFadv[B₀, F] + PRFadv[B₁, F]`.
* `ReductionLaw` is the law of `B_b` against the PRF challenger for every deterministic function
  `g : {0,1}^n → {0,1}^m` (`PRFMAC.DetFun`, the functions of both experiments): `B_b` outputs
  `[true]` with the probability that `A` does against the counter-mode challenger built on `g`.
* `ℓ ≤ 2^n` (implied by the bits condition; the book assumes `N ≥ 2ℓ`) makes the counters of one
  query distinct.
* The Games of the book's proof are stated for any oracle program `P` (the adversary's program
  `A.machine.runOracle A.time w`), with the challenger's state carrying the table, the IVs and the
  hit flag; Game 1 is `game1`.

## Open parts (theorem nodes)

* `Foundations.CTR.impl_exists`: machines of `E` (draw `x`, call `F`'s machine at
  `x, …, x + v − 1`, xor) and `D` with the laws `IsCTRImpl` and a cost polynomial in `PRF.cost f`.
* `Foundations.CTR.reduction_exists`: the wrappers `B_b` (inline `A`, answer each query by drawing
  `x`, querying the own PRF oracle `v` times and xoring) with `cost B_b ≤ R · cost A`.
-/

namespace Foundations.CTR

open SigabaNeo Cslib OTP
open scoped ENNReal

/-! ### Blocks and the counter -/

/-- The blocks of `n` bits, as functions (`PRF.Funs n m = Blk n → Blk m`). -/
abbrev Blk (n : ℕ) : Type := Fin n → Bool

/-- The counter `x + j mod 2^n` on `n`-bit blocks (bits read least significant first). -/
def ctr (n : ℕ) (x : Blk n) (j : ℕ) : Blk n :=
  (BitString.equivFin n).symm
    ⟨((BitString.equivFin n x : ℕ) + j) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩

theorem val_ctr (n : ℕ) (x : Blk n) (j : ℕ) :
    (BitString.equivFin n (ctr n x j) : ℕ) = ((BitString.equivFin n x : ℕ) + j) % 2 ^ n := by
  simp [ctr]

theorem ctr_eq_iff (n : ℕ) (x x' : Blk n) (j j' : ℕ) :
    ctr n x j = ctr n x' j' ↔
      ((BitString.equivFin n x : ℕ) + j) % 2 ^ n = ((BitString.equivFin n x' : ℕ) + j') % 2 ^ n := by
  constructor
  · intro h
    rw [← val_ctr, ← val_ctr, h]
  · intro h
    apply (BitString.equivFin n).injective
    exact Fin.ext (by rw [val_ctr, val_ctr, h])

/-- Distinct offsets below `2^n` give distinct counters. -/
theorem ctr_ne (n : ℕ) (x : Blk n) {j j' : ℕ} (hj : j < 2 ^ n) (hj' : j' < 2 ^ n)
    (h : j ≠ j') : ctr n x j ≠ ctr n x j' := by
  intro he
  rw [ctr_eq_iff] at he
  have hm : j ≡ j' [MOD 2 ^ n] := Nat.ModEq.add_left_cancel' _ he
  exact h (by rw [← Nat.mod_eq_of_lt hj, ← Nat.mod_eq_of_lt hj']; exact hm)

/-- **Overlapping counters.** If `x + j = x' + j' mod 2^n` with `j < ℓ ≤ 2^n`, then `x` is
`x' + d − (ℓ − 1)` for the offset `d = j' + (ℓ − 1) − j`. -/
theorem eq_ctr_of_ctr_eq (n ℓ : ℕ) (hℓ : ℓ ≤ 2 ^ n) (x x' : Blk n) {j j' : ℕ} (hj : j < ℓ)
    (h : ctr n x j = ctr n x' j') :
    x = ctr n x' (j' + (ℓ - 1) - j + 2 ^ n - (ℓ - 1)) := by
  rw [ctr_eq_iff] at h
  apply (BitString.equivFin n).injective
  apply Fin.ext
  rw [val_ctr]
  set a := (BitString.equivFin n x : ℕ)
  set a' := (BitString.equivFin n x' : ℕ)
  have ha : a < 2 ^ n := (BitString.equivFin n x).isLt
  have e1 : j' + (ℓ - 1) - j + 2 ^ n - (ℓ - 1) = j' + (2 ^ n - j) := by omega
  rw [e1]
  have h2 : (a + j + (2 ^ n - j)) % 2 ^ n = (a' + j' + (2 ^ n - j)) % 2 ^ n :=
    Nat.ModEq.add_right _ h
  have e2 : a + j + (2 ^ n - j) = a + 2 ^ n := by omega
  rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt ha] at h2
  rw [h2]
  congr 1
  omega

/-! ### Uniform blocks -/

/-- `v` independent uniform blocks of `m` bits. -/
noncomputable def blocksU (m : ℕ) : ℕ → PMF (List (Blk m))
  | 0 => PMF.pure []
  | k + 1 => (Probability.PMF.uniformOfFintype (Blk m)).bind fun y =>
      (blocksU m k).map (y :: ·)

theorem length_of_mem_blocksU (m : ℕ) : ∀ (k : ℕ) (ys : List (Blk m)),
    ys ∈ (blocksU m k).support → ys.length = k
  | 0, ys, h => by
    simp only [blocksU, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; rfl
  | k + 1, ys, h => by
    simp only [blocksU, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at h
    obtain ⟨y, -, zs, hz, rfl⟩ := h
    simp [length_of_mem_blocksU m k zs hz]

/-- The bits of `v` uniform blocks form a uniform word of `v · m` bits. -/
theorem blocksU_map_flat (m : ℕ) : ∀ k : ℕ,
    (blocksU m k).map (fun ys => ys.flatMap PRF.funWord) = uniformWord (k * m)
  | 0 => by simp [blocksU, uniformWord]
  | k + 1 => by
    rw [blocksU, PMF.map_bind, show (k + 1) * m = m + k * m by ring, uniformWord,
      BitString.uniformList_add, BitString.uniformList, PMF.bind_map]
    congr 1
    funext y
    have h := blocksU_map_flat m k
    rw [uniformWord] at h
    simp only [Function.comp_apply]
    rw [← h, PMF.map_comp, PMF.map_comp]
    rfl


theorem lookup_isSome {α β : Type} [DecidableEq α] (k : α) :
    ∀ c : List (α × β), (c.lookup k).isSome ↔ k ∈ c.map Prod.fst
  | [] => by simp
  | (a, b) :: c => by
    by_cases h : k = a
    · subst h; simp [List.lookup]
    · have : (k == a) = false := by simpa using h
      simp [List.lookup, this, lookup_isSome k c, h]

/-! ### The counter-mode laws on words -/

/-- The number of `m`-bit blocks of a message. -/
def blocks (m : ℕ) (msg : List Bool) : ℕ := msg.length / m

/-- The counter `x + j` on words of `n` bits. -/
def ctrW (n : ℕ) (x : List Bool) (j : ℕ) : List Bool := PRF.funWord (ctr n (PRF.wordFun n x) j)

/-- The pad `F(k, x + i) ‖ … ‖ F(k, x + i + k − 1)` for the function `g = F(k, ·)`. -/
noncomputable def padW (n : ℕ) (g : List Bool → PMF (List Bool)) (x : List Bool) :
    ℕ → ℕ → PMF (List Bool)
  | _, 0 => PMF.pure []
  | i, k + 1 => (g (ctrW n x i)).bind fun y => (padW n g x (i + 1) k).map (y ++ ·)

/-- **Randomized counter-mode encryption** with `g = F(k, ·)`: `x ←R {0,1}^n`, and the
ciphertext `(x, m ⊕ g(x) ‖ g(x + 1) ‖ … ‖ g(x + v − 1))` (the word `encodeTuple [x, c]`), where
`v` is the number of blocks of `m`. -/
noncomputable def encLaw (n m : ℕ) (g : List Bool → PMF (List Bool)) (msg : List Bool) :
    PMF (List Bool) :=
  (uniformWord n).bind fun x =>
    (padW n g x 0 (blocks m msg)).map fun pad => encodeTuple [x, xorWord msg pad]

/-- **Counter-mode decryption** of `(x, c)` with `g = F(k, ·)`: `c ⊕ g(x) ‖ … ‖ g(x + v − 1)`. -/
noncomputable def decLaw (n m : ℕ) (g : List Bool → PMF (List Bool)) (x c : List Bool) :
    PMF (List Bool) :=
  (padW n g x 0 (blocks m c)).map (xorWord c)

/-! ### The typed counter-mode program -/

/-- The oracle program querying `f` at `x + i, …, x + i + k − 1`. -/
def maskQ (n m : ℕ) (x : Blk n) :
    ℕ → ℕ → ProbOracleComp (fun _ : Blk n => Blk m) (List (Blk m))
  | _, 0 => pure []
  | i, k + 1 => ProbOracleComp.query (spec := fun _ : Blk n => Blk m) (ctr n x i) >>= fun y =>
      (y :: ·) <$> maskQ n m x (i + 1) k

/-- The ciphertext word of the IV `x` and the pad blocks `ys`. -/
def cw (msg : List Bool) {n m : ℕ} (x : Blk n) (ys : List (Blk m)) : List Bool :=
  encodeTuple [PRF.funWord x, xorWord msg (ys.flatMap PRF.funWord)]

/-- The challenger's answer to the query `q` of Experiment `b`, as a program querying `f`. -/
noncomputable def qprog (p : Cipher.Params) (n m : ℕ) (b : Bool) (q : Fin 1 × List Bool) :
    ProbOracleComp (fun _ : Blk n => Blk m) (List Bool) :=
  match CPACipher.lorPair p b q.2 with
  | none => pure []
  | some msg => ProbOracleComp.sample (ProbComp.uniform (Blk n)) >>= fun x =>
      cw msg x <$> maskQ n m x 0 (blocks m msg)

/-- The values `f(x + i), …, f(x + i + k − 1)`. -/
def fvals {n m : ℕ} (f : PRF.Funs n m) (x : Blk n) (i k : ℕ) : List (Blk m) :=
  (List.range' i k).map fun j => f (ctr n x j)

/-- The read-only oracle answering `f`. -/
noncomputable def roF {n m : ℕ} (f : PRF.Funs n m) :
    (q : Blk n) → StateT Unit PMF (Blk m) := fun q s => PMF.map (fun x => (x, s)) (PMF.pure (f q))

theorem runWith_roF_maskQ {n m : ℕ} (f : PRF.Funs n m) (x : Blk n) :
    ∀ (k i : ℕ) (u : Unit),
      ProbOracleComp.runWith (roF f) (maskQ n m x i k) u = PMF.pure (fvals f x i k, u)
  | 0, i, u => by simp [maskQ, fvals]
  | k + 1, i, u => by
    simp only [maskQ, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_map, roF, PMF.pure_map, PMF.pure_bind]
    rw [runWith_roF_maskQ f x k (i + 1)]
    simp [fvals, List.range'_succ]

theorem padW_applyFun {n m : ℕ} (f : PRF.Funs n m) (x : Blk n) :
    ∀ k i : ℕ, padW n (PRF.applyFun f) (PRF.funWord x) i k =
      PMF.pure ((fvals f x i k).flatMap PRF.funWord)
  | 0, i => by simp [padW, fvals]
  | k + 1, i => by
    rw [padW, padW_applyFun f x k (i + 1)]
    simp [PRF.applyFun, ctrW, PRF.wordFun_funWord, fvals, List.range'_succ]

/-- With a fixed function `f`, the counter-mode challenger is the program `qprog` run against
`f`. -/
theorem cpaOracle_applyFun (p : Cipher.Params) (n m : ℕ) (b : Bool) (f : PRF.Funs n m)
    (q : Fin 1 × List Bool) (u : Unit) :
    CPACipher.cpaOracle p (encLaw n m (PRF.applyFun f)) b q u =
      ProbOracleComp.runWith (roF f) (qprog p n m b q) u := by
  unfold CPACipher.cpaOracle qprog
  rcases CPACipher.lorPair p b q.2 with _ | msg
  · simp
  · simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_map, ProbComp.eval_uniform]
    rw [encLaw, uniformWord, BitString.uniformList, PMF.bind_map, PMF.map_bind]
    congr 1
    funext x
    rw [Function.comp_apply, show List.ofFn x = PRF.funWord x from rfl, padW_applyFun,
      runWith_roF_maskQ]
    simp [cw]


/-! ### Game 2: the lazily sampled random function ("faithful gnome") -/

/-- The lazily sampled random function on `n`-bit blocks with `m`-bit values. -/
noncomputable def memoO (n m : ℕ) : (q : Blk n) → StateT (List (Blk n × Blk m)) PMF (Blk m) :=
  memoize fun _ => Probability.PMF.uniformOfFintype (Blk m)

/-- The state of the hybrid challengers: the table of the random function, the IVs drawn so far,
and the flag recording that a counter block hit the table. -/
abbrev St (n m : ℕ) : Type := List (Blk n × Blk m) × List (Blk n) × Bool

/-- A counter block `x, …, x + v − 1` hits the table `c`. -/
def hitB {n m : ℕ} (x : Blk n) (v : ℕ) (c : List (Blk n × Blk m)) : Bool :=
  decide (∃ j < v, ctr n x j ∈ c.map Prod.fst)

/-- **The lazy challenger** (Game 2): the IV `x` is uniform, the pad blocks are the lazily sampled
random function at `x, …, x + v − 1`; the IV is recorded and the flag raised on a hit. -/
noncomputable def lazyO (p : Cipher.Params) (n m : ℕ) (b : Bool) :
    (q : Fin 1 × List Bool) → StateT (St n m) PMF (List Bool) := fun q s =>
  match CPACipher.lorPair p b q.2 with
  | none => PMF.pure ([], s)
  | some msg => (Probability.PMF.uniformOfFintype (Blk n)).bind fun x =>
      (ProbOracleComp.runWith (memoO n m) (maskQ n m x 0 (blocks m msg)) s.1).map fun r =>
        (cw msg x r.1, (r.2, x :: s.2.1, s.2.2 || hitB x (blocks m msg) s.1))

theorem lazyO_map (p : Cipher.Params) (n m : ℕ) (b : Bool) (q : Fin 1 × List Bool)
    (s : St n m) :
    (lazyO p n m b q s).map (fun x => match x with | (a, s') => (a, s'.1)) =
      ProbOracleComp.runWith (memoO n m) (qprog p n m b q) s.1 := by
  unfold lazyO qprog
  rcases CPACipher.lorPair p b q.2 with _ | msg
  · simp
  · simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_map,
      ProbComp.eval_uniform, PMF.map_bind, PMF.map_comp]
    rfl

/-- **Games 1 = 2.** Running any program against the counter-mode challenger of a uniformly
random function `f ←R Funs[{0,1}^n, {0,1}^m]` is running it against the lazy challenger. -/
theorem idealRun_eq_lazy (p : Cipher.Params) (n m : ℕ) (b : Bool) {α : Type}
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) :
    (Probability.PMF.uniformOfFintype (PRF.Funs n m)).bind (fun f =>
        ProbOracleComp.runWith (CPACipher.cpaOracle p (encLaw n m (PRF.applyFun f)) b) P ()) =
      (ProbOracleComp.runWith (lazyO p n m b) P ([], [], false)).map (fun x => (x.1, ())) := by
  have h1 : ∀ f : PRF.Funs n m,
      ProbOracleComp.runWith (CPACipher.cpaOracle p (encLaw n m (PRF.applyFun f)) b) P () =
        (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (f q))
          (ProbOracleComp.simulate (qprog p n m b) P)).map (fun x => (x, ())) := by
    intro f
    have e : CPACipher.cpaOracle p (encLaw n m (PRF.applyFun f)) b =
        fun q => ProbOracleComp.runWith (roF f) (qprog p n m b q) := by
      funext q u
      exact cpaOracle_applyFun p n m b f q u
    rw [e, ProbOracleComp.simulate, ← ProbOracleComp.runWith_interpret_sumHandler]
    exact ProbOracleComp.runWith_readOnly (fun q _ => PMF.pure (f q)) _ ()
  simp only [h1]
  rw [← PMF.map_bind, ← Probability.PMF.pi_uniformOfFintype]
  have h2 := RandomOracle.interpret_prob_eq_memoize
    (fun _ : Blk n => Probability.PMF.uniformOfFintype (Blk m))
    (ProbOracleComp.simulate (qprog p n m b) P)
  simp only [Probability.PMF.monad_bind_eq_bind] at h2
  have h3 : (Probability.PMF.pi fun _ : Blk n => Probability.PMF.uniformOfFintype (Blk m)).bind
      (fun f => OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (f q))
        (ProbOracleComp.simulate (qprog p n m b) P)) =
      PMF.map Prod.fst (ProbOracleComp.runWith (memoO n m)
        (ProbOracleComp.simulate (qprog p n m b) P) []) := h2
  rw [h3, ProbOracleComp.simulate, ProbOracleComp.runWith_interpret_sumHandler]
  have h4 := ProbOracleComp.runWith_map_state (lazyO p n m b)
    (fun q => ProbOracleComp.runWith (memoO n m) (qprog p n m b q)) (fun s => s.1)
    (fun q s => lazyO_map p n m b q s) P ([], [], false)
  rw [← h4, PMF.map_comp, PMF.map_comp]
  rfl


/-! ### Game 3: fresh pads, identical until a hit -/

/-- The table after the fresh values `ys` at `x + i, x + i + 1, …` (in the order of `memoize`). -/
def newCache (n m : ℕ) (x : Blk n) : ℕ → List (Blk m) → List (Blk n × Blk m) →
    List (Blk n × Blk m)
  | _, [], c => c
  | i, y :: ys, c => newCache n m x (i + 1) ys ((ctr n x i, y) :: c)

/-- **The fresh challenger** (Game 3): fresh uniform pad blocks, the same bookkeeping. -/
noncomputable def freshO (p : Cipher.Params) (n m : ℕ) (b : Bool) :
    (q : Fin 1 × List Bool) → StateT (St n m) PMF (List Bool) := fun q s =>
  match CPACipher.lorPair p b q.2 with
  | none => PMF.pure ([], s)
  | some msg => (Probability.PMF.uniformOfFintype (Blk n)).bind fun x =>
      (blocksU m (blocks m msg)).map fun ys =>
        (cw msg x ys, (newCache n m x 0 ys s.1, x :: s.2.1, s.2.2 || hitB x (blocks m msg) s.1))

/-- Without a hit and with distinct counters, the lazy random function answers fresh values. -/
theorem memo_noHit {n m : ℕ} (x : Blk n) : ∀ (k i : ℕ) (c : List (Blk n × Blk m)),
    (∀ j < k, ctr n x (i + j) ∉ c.map Prod.fst) →
    (∀ a a', i ≤ a → a < i + k → i ≤ a' → a' < i + k → a ≠ a' → ctr n x a ≠ ctr n x a') →
    ProbOracleComp.runWith (memoO n m) (maskQ n m x i k) c =
      (blocksU m k).map fun ys => (ys, newCache n m x i ys c)
  | 0, i, c, _, _ => by simp [maskQ, blocksU, newCache]
  | k + 1, i, c, hc, hd => by
    have hnone : c.lookup (ctr n x i) = none := by
      have h0 := hc 0 (Nat.zero_lt_succ k)
      rw [Nat.add_zero, ← lookup_isSome] at h0
      cases hl : c.lookup (ctr n x i) with
      | none => rfl
      | some v => rw [hl] at h0; exact absurd rfl h0
    simp only [maskQ, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_map]
    rw [memoO, memoize_of_none _ _ _ hnone]
    simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind, blocksU, PMF.map_bind]
    congr 1
    funext y
    have hc' : ∀ j < k, ctr n x (i + 1 + j) ∉ ((ctr n x i, y) :: c).map Prod.fst := by
      intro j hj hmem
      simp only [List.map_cons, List.mem_cons] at hmem
      rcases hmem with h | h
      · exact hd (i + 1 + j) i (by omega) (by omega) le_rfl (by omega) (by omega) h
      · exact hc (j + 1) (by omega) (by rw [show i + (j + 1) = i + 1 + j by ring]; exact h)
    have hd' : ∀ a a', i + 1 ≤ a → a < i + 1 + k → i + 1 ≤ a' → a' < i + 1 + k → a ≠ a' →
        ctr n x a ≠ ctr n x a' := fun a a' h1 h2 h3 h4 h5 =>
      hd a a' (by omega) (by omega) (by omega) (by omega) h5
    have ih := memo_noHit x k (i + 1) _ hc' hd'
    rw [memoO] at ih
    rw [ih, PMF.map_comp, PMF.map_comp]
    rfl

/-- A well-formed query of Experiment `b` selects a message. -/
theorem isMsg_of_lorPair {p : Cipher.Params} {b : Bool} {q msg : List Bool}
    (h : CPACipher.lorPair p b q = some msg) : Cipher.IsMsg p msg := by
  unfold CPACipher.lorPair at h
  rcases hq : decodeArgs 2 q with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩ <;>
    rw [hq] at h <;> simp only [reduceCtorEq] at h
  split_ifs at h with hv hb
  · simp only [Option.some.injEq] at h
    exact h ▸ hv.2.1
  · simp only [Option.some.injEq] at h
    exact h ▸ hv.1

/-- **Games 2 and 3 are identical until a hit**, when messages have at most `2^n` blocks. -/
theorem identicalUntilBad (p : Cipher.Params) (n m : ℕ) (b : Bool)
    (hv : ∀ msg, Cipher.IsMsg p msg → blocks m msg ≤ 2 ^ n) :
    ProbOracleComp.IdenticalUntilBad (lazyO p n m b) (freshO p n m b)
      (fun s : St n m => s.2.2 = true) := by
  refine OracleComp.IdenticalUntilBad.probOracleComp ⟨?_, ?_, ?_⟩
  · intro q s hs a s' hs'
    unfold lazyO freshO
    rcases hq : CPACipher.lorPair p b q.2 with _ | msg
    · rfl
    · simp only
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun x => ?_
      congr 1
      by_cases hx : hitB x (blocks m msg) s.1 = true
      · have z : ∀ μ : PMF (List Bool × St n m), (∀ y ∈ μ.support, y.2.2.2 = true) →
            μ (a, s') = 0 := fun μ hμ =>
          (PMF.apply_eq_zero_iff _ _).mpr fun hm => hs' (hμ _ hm)
        rw [z, z]
        · intro y hy
          obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
          simp [hx]
        · intro y hy
          obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
          simp [hx]
      · have hx' : ∀ j < blocks m msg, ctr n x (0 + j) ∉ s.1.map Prod.fst := by
          intro j hj hmem
          apply hx
          simp only [hitB, decide_eq_true_eq]
          exact ⟨j, hj, by simpa using hmem⟩
        have hvm := hv msg (isMsg_of_lorPair hq)
        rw [memo_noHit x _ 0 s.1 hx' (fun a a' _ ha _ ha' h =>
          ctr_ne n x (by omega) (by omega) h), PMF.map_comp]
        rfl
  · intro q s hs y hy
    unfold lazyO at hy
    rcases hq : CPACipher.lorPair p b q.2 with _ | msg <;> rw [hq] at hy
    · rw [PMF.mem_support_pure_iff] at hy; rw [hy]; exact hs
    · obtain ⟨x, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      simp [hs]
  · intro q s hs y hy
    unfold freshO at hy
    rcases hq : CPACipher.lorPair p b q.2 with _ | msg <;> rw [hq] at hy
    · rw [PMF.mem_support_pure_iff] at hy; rw [hy]; exact hs
    · obtain ⟨x, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      simp [hs]


/-! ### The probability of a hit (the counter-overlap bound) -/

/-- The table is covered by the counter intervals `x', …, x' + ℓ − 1` of the recorded IVs. -/
def Inv {n m : ℕ} (ℓ : ℕ) (s : St n m) : Prop :=
  ∀ z ∈ s.1.map Prod.fst, ∃ x' ∈ s.2.1, ∃ j' < ℓ, z = ctr n x' j'

/-- The bad states of the bound: a hit, or a table not covered by the recorded IVs. -/
def Bad' {n m : ℕ} (ℓ : ℕ) (s : St n m) : Prop := s.2.2 = true ∨ ¬ Inv ℓ s

theorem mem_newCache {n m : ℕ} (x : Blk n) : ∀ (ys : List (Blk m)) (i : ℕ)
    (c : List (Blk n × Blk m)) (z : Blk n), z ∈ (newCache n m x i ys c).map Prod.fst →
      z ∈ c.map Prod.fst ∨ ∃ j < ys.length, z = ctr n x (i + j)
  | [], i, c, z, h => Or.inl h
  | y :: ys, i, c, z, h => by
    rcases mem_newCache x ys (i + 1) _ z h with h' | ⟨j, hj, rfl⟩
    · simp only [List.map_cons, List.mem_cons] at h'
      rcases h' with rfl | h'
      · exact Or.inr ⟨0, by simp, by simp⟩
      · exact Or.inl h'
    · exact Or.inr ⟨j + 1, by simp; omega, by rw [show i + 1 + j = i + (j + 1) by ring]⟩

/-- The IVs `x` whose interval of `v ≤ ℓ` counters meets an interval of a recorded IV. -/
def targets (n ℓ : ℕ) (ivs : List (Blk n)) : List (Blk n) :=
  ivs.flatMap fun x' => (List.range (2 * ℓ - 1)).map fun d => ctr n x' (d + 2 ^ n - (ℓ - 1))

theorem length_targets (n ℓ : ℕ) (ivs : List (Blk n)) :
    (targets n ℓ ivs).length = ivs.length * (2 * ℓ - 1) := by
  induction ivs with
  | nil => simp [targets]
  | cons x ivs ih =>
    simp only [targets, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range] at ih ⊢
    rw [ih, List.length_cons]
    ring

theorem mem_targets_of_hit {n m : ℕ} (ℓ : ℕ) (hℓ : ℓ ≤ 2 ^ n) (s : St n m) (hs : Inv ℓ s)
    (x : Blk n) (v : ℕ) (hv : v ≤ ℓ) (h : hitB x v s.1 = true) : x ∈ targets n ℓ s.2.1 := by
  simp only [hitB, decide_eq_true_eq] at h
  obtain ⟨j, hj, hmem⟩ := h
  obtain ⟨x', hx', j', hj', he⟩ := hs _ hmem
  have := eq_ctr_of_ctr_eq n ℓ hℓ x x' (by omega : j < ℓ) he
  simp only [targets, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨x', hx', j' + (ℓ - 1) - j, by omega, this.symm⟩

/-- A uniform block lies in a list with probability at most its length over `2^n`. -/
theorem uniform_mem_le (n : ℕ) (T : List (Blk n)) :
    (Probability.PMF.uniformOfFintype (Blk n)).toOuterMeasure {x | x ∈ T} ≤
      (T.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  classical
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype]
  have hcard : (Fintype.card (Blk n) : ℝ≥0∞) = 2 ^ n := by simp
  rw [hcard]
  gcongr
  have hsub : Finset.univ.filter (· ∈ {x : Blk n | x ∈ T}) ⊆ T.toFinset := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
    exact List.mem_toFinset.mpr ha
  exact_mod_cast (Finset.card_le_card hsub).trans (List.toFinset_card_le T)

/-- **The counter-overlap bound** (Boneh–Shoup (5.20)): against the fresh challenger, a program
making at most `Q` queries raises the flag with probability at most
`C(Q, 2) · (2ℓ − 1) / 2^n`, when messages have at most `ℓ ≤ 2^n` blocks. -/
theorem fresh_bad_le (p : Cipher.Params) (n m ℓ : ℕ) (b : Bool) (hℓ : ℓ ≤ 2 ^ n)
    (hv : ∀ msg, Cipher.IsMsg p msg → blocks m msg ≤ ℓ) {α : Type}
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) {Q : ℕ}
    (hQ : P.IsQueryBounded Q) :
    (ProbOracleComp.runWith (freshO p n m b) P ([], [], false)).toOuterMeasure
        {x | x.2.2.2 = true} ≤
      (Q.choose 2 * (2 * ℓ - 1) : ℕ) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have key := ProbOracleComp.toOuterMeasure_bad_choose_two_le (handler := freshO p n m b)
    (bad := Bad' ℓ) (fun s => s.2.1.length) ((2 * ℓ - 1 : ℕ) * ((2 : ℝ≥0∞) ^ n)⁻¹)
    (fun q s hs => ?_) (fun q s hs y hy _ => ?_) hQ (s := ([], [], false))
    (by simp [Bad', Inv])
  · refine (MeasureTheory.measure_mono (μ := (ProbOracleComp.runWith (freshO p n m b) P
      ([], [], false)).toOuterMeasure) (fun x hx => Or.inl hx)).trans (key.trans (le_of_eq ?_))
    simp only [List.length_nil, mul_zero, zero_add]
    push_cast
    ring
  · classical
    simp only [Bad', not_or, Bool.not_eq_true] at hs
    obtain ⟨hf, hinv⟩ := hs
    have hinv : Inv ℓ s := not_not.mp hinv
    unfold freshO
    rcases hq : CPACipher.lorPair p b q.2 with _ | msg
    · simp only
      rw [PMF.toOuterMeasure_pure_apply, ite_eq_right_iff.mpr]
      · exact zero_le
      · intro h; simp [Bad', hf, hinv] at h
    · simp only
      have hvm := hv msg (isMsg_of_lorPair hq)
      refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {x | x ∈ targets n ℓ s.2.1} _ 0
        fun x _ hx => le_of_eq ?_).trans ?_
      · rw [PMF.toOuterMeasure_apply_eq_zero_iff]
        refine Set.disjoint_left.mpr fun y hy hbad => ?_
        obtain ⟨ys, hys, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
        have hhit : hitB x (blocks m msg) s.1 = false := by
          by_contra hc
          exact hx (mem_targets_of_hit ℓ hℓ s hinv x _ hvm (by simpa using hc))
        have hlen := length_of_mem_blocksU m _ ys hys
        simp only [Set.mem_ofPred_eq, hf, hhit, Bool.or_false] at hbad
        rcases hbad with hbad | hbad
        · exact Bool.false_ne_true hbad
        apply hbad
        intro z hz
        rcases mem_newCache x ys 0 s.1 z hz with h | ⟨j, hj, rfl⟩
        · obtain ⟨x', hx', j', hj', rfl⟩ := hinv z h
          exact ⟨x', List.mem_cons_of_mem _ hx', j', hj', rfl⟩
        · exact ⟨x, List.mem_cons_self, j, by omega, by simp⟩
      · rw [add_zero]
        refine (uniform_mem_le n _).trans (le_of_eq ?_)
        rw [length_targets]
        push_cast
        ring
  · unfold freshO at hy
    rcases hq : CPACipher.lorPair p b q.2 with _ | msg <;> rw [hq] at hy
    · rw [PMF.mem_support_pure_iff] at hy; subst hy; exact Nat.le_succ _
    · obtain ⟨x, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      simp


/-! ### Game 3 does not depend on `b` (one-time pads) -/

/-- The table keys after `k` counters from `x + i`. -/
def newKeys (n : ℕ) (x : Blk n) : ℕ → ℕ → List (Blk n) → List (Blk n)
  | _, 0, ks => ks
  | i, k + 1, ks => newKeys n x (i + 1) k (ctr n x i :: ks)

theorem newCache_keys {n m : ℕ} (x : Blk n) : ∀ (ys : List (Blk m)) (i : ℕ)
    (c : List (Blk n × Blk m)),
    (newCache n m x i ys c).map Prod.fst = newKeys n x i ys.length (c.map Prod.fst)
  | [], i, c => rfl
  | y :: ys, i, c => by
    rw [newCache, newCache_keys x ys (i + 1), List.length_cons, newKeys]
    rfl

/-- The keys-only state. -/
abbrev StK (n : ℕ) : Type := List (Blk n) × List (Blk n) × Bool

/-- The fresh challenger seen through the keys of its table: it answers `(x, c)` with a uniform
`c` of the message's length. -/
noncomputable def freshK (p : Cipher.Params) (n m : ℕ) (b : Bool) :
    (q : Fin 1 × List Bool) → StateT (StK n) PMF (List Bool) := fun q s =>
  match (CPACipher.lorPair p b q.2).map List.length with
  | none => PMF.pure ([], s)
  | some L => (Probability.PMF.uniformOfFintype (Blk n)).bind fun x =>
      (uniformWord L).map fun c =>
        (encodeTuple [PRF.funWord x, c], (newKeys n x 0 (L / m) s.1, x :: s.2.1,
          s.2.2 || decide (∃ j < L / m, ctr n x j ∈ s.1)))

/-- The two messages of a query have the same length. -/
theorem lorPair_map_length (p : Cipher.Params) (q : List Bool) :
    (CPACipher.lorPair p false q).map List.length = (CPACipher.lorPair p true q).map List.length := by
  unfold CPACipher.lorPair
  rcases decodeArgs 2 q with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩ <;> try rfl
  simp only
  by_cases hv : Cipher.IsMsg p m₀ ∧ Cipher.IsMsg p m₁ ∧ m₀.length = m₁.length
  · simp [hv]
  · simp [hv]

theorem freshK_indep (p : Cipher.Params) (n m : ℕ) : freshK p n m false = freshK p n m true := by
  funext q s
  unfold freshK
  rw [lorPair_map_length]

theorem freshO_map (p : Cipher.Params) (n m : ℕ) (b : Bool)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → blocks m msg * m = msg.length)
    (q : Fin 1 × List Bool) (s : St n m) :
    (freshO p n m b q s).map (fun x => match x with | (a, s') => (a, (s'.1.map Prod.fst, s'.2))) =
      freshK p n m b q (s.1.map Prod.fst, s.2) := by
  unfold freshO freshK
  rcases hq : CPACipher.lorPair p b q.2 with _ | msg
  · simp
  · simp only [Option.map_some, PMF.map_bind]
    congr 1
    funext x
    have hL := hmsg msg (isMsg_of_lorPair hq)
    have e2 : (blocksU m (blocks m msg)).map (fun ys => xorWord msg (ys.flatMap PRF.funWord)) =
        uniformWord msg.length := by
      rw [show (fun ys : List (Blk m) => xorWord msg (ys.flatMap PRF.funWord)) =
          (fun w => xorWord msg w) ∘ (fun ys => ys.flatMap PRF.funWord) from rfl,
        ← PMF.map_comp, blocksU_map_flat, hL, ← PMF.bind_pure_comp]
      exact StreamCipher.uniformWord_bind_xorWord _ msg le_rfl
    rw [← e2, PMF.map_comp, PMF.map_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ys hys => ?_
    simp only [Function.comp_apply, cw, newCache_keys, length_of_mem_blocksU m _ ys hys]
    rfl


/-! ### Games 1 to 3 -/

theorem bind_fst_apply {σ : Type} (μ : PMF (List Bool × σ)) :
    (μ.bind fun x => PMF.pure x.1) [true] = μ.toOuterMeasure {x | x.1 = [true]} := by
  rw [show (fun x : List Bool × σ => PMF.pure x.1) = PMF.pure ∘ Prod.fst from rfl,
    PMF.bind_pure_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

theorem toOuterMeasure_map_out {σ τ : Type} (μ : PMF (List Bool × σ)) (f : σ → τ) :
    (μ.map fun x => (x.1, f x.2)).toOuterMeasure {x | x.1 = [true]} =
      μ.toOuterMeasure {x | x.1 = [true]} := by
  rw [PMF.toOuterMeasure_map_apply]
  rfl

/-- Game 1 of Experiment `b` for the program `P`: `f ←R Funs[{0,1}^n, {0,1}^m]`, and `P` runs
against the counter-mode challenger of `f`. -/
noncomputable def game1 (p : Cipher.Params) (n m : ℕ) (b : Bool)
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (List Bool)) :
    PMF (List Bool × Unit) :=
  (Probability.PMF.uniformOfFintype (PRF.Funs n m)).bind fun f =>
    ProbOracleComp.runWith (CPACipher.cpaOracle p (encLaw n m (PRF.applyFun f)) b) P ()

/-- **Theorem 5.3 against a random function** (Games 1–3 of the proof): a program making at most
`Q` queries, with messages of at most `ℓ ≤ 2^n` blocks of `m` bits, outputs `1` in the two
experiments against a uniformly random function with probabilities that differ by at most
`2 · C(Q, 2) · (2ℓ − 1) / 2^n` (at most `2Q²ℓ/N`). -/
theorem game1_diff_le (p : Cipher.Params) (n m ℓ : ℕ) (hℓ : ℓ ≤ 2 ^ n)
    (hv : ∀ msg, Cipher.IsMsg p msg → blocks m msg ≤ ℓ)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → blocks m msg * m = msg.length)
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (List Bool)) {Q : ℕ}
    (hQ : P.IsQueryBounded Q) :
    |((game1 p n m false P).toOuterMeasure {x | x.1 = [true]}).toReal -
        ((game1 p n m true P).toOuterMeasure {x | x.1 = [true]}).toReal| ≤
      2 * ((Q.choose 2 * (2 * ℓ - 1) : ℕ) / 2 ^ n : ℝ) := by
  have hvn : ∀ msg, Cipher.IsMsg p msg → blocks m msg ≤ 2 ^ n := fun msg h => (hv msg h).trans hℓ
  have hlazy : ∀ b, (game1 p n m b P).toOuterMeasure {x | x.1 = [true]} =
      (ProbOracleComp.runWith (lazyO p n m b) P ([], [], false)).toOuterMeasure
        {x | x.1 = [true]} := by
    intro b
    rw [game1, idealRun_eq_lazy]
    exact toOuterMeasure_map_out _ (fun _ => ())
  have hbound : ∀ b, |((ProbOracleComp.runWith (lazyO p n m b) P ([], [], false)).toOuterMeasure
        {x | x.1 = [true]}).toReal -
      ((ProbOracleComp.runWith (freshO p n m b) P ([], [], false)).toOuterMeasure
        {x | x.1 = [true]}).toReal| ≤ ((Q.choose 2 * (2 * ℓ - 1) : ℕ) / 2 ^ n : ℝ) := by
    intro b
    have hI := identicalUntilBad p n m b hvn
    have h1 := hI.abs_sub_le P ([], [], false) (fun x => PMF.pure x.1) [true]
    rw [bind_fst_apply, bind_fst_apply, hI.bad_eq] at h1
    refine h1.trans ?_
    have h2 := fresh_bad_le p n m ℓ b hℓ hv P hQ
    have hne : ((Q.choose 2 * (2 * ℓ - 1) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero))
    refine (ENNReal.toReal_mono hne h2).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat, div_eq_mul_inv]
  have hfresh : (ProbOracleComp.runWith (freshO p n m false) P ([], [], false)).toOuterMeasure
        {x | x.1 = [true]} =
      (ProbOracleComp.runWith (freshO p n m true) P ([], [], false)).toOuterMeasure
        {x | x.1 = [true]} := by
    have e : ∀ b, (ProbOracleComp.runWith (freshO p n m b) P ([], [], false)).toOuterMeasure
        {x | x.1 = [true]} =
        (ProbOracleComp.runWith (freshK p n m b) P ([], [], false)).toOuterMeasure
          {x | x.1 = [true]} := by
      intro b
      have h := ProbOracleComp.runWith_map_state (freshO p n m b) (freshK p n m b)
        (fun s => (s.1.map Prod.fst, s.2)) (fun q s => freshO_map p n m b hmsg q s) P
        ([], [], false)
      rw [← toOuterMeasure_map_out _ (fun s : St n m => (s.1.map Prod.fst, s.2))]
      exact congrArg (fun μ => PMF.toOuterMeasure μ {x | x.1 = [true]}) h
    rw [e, e, freshK_indep]
  rw [hlazy, hlazy]
  have h0 := hbound false
  have h1 := hbound true
  rw [hfresh] at h0
  rw [abs_le] at h0 h1 ⊢
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]


/-! ### The cipher and its parameters -/

/-- The parameters of the counter-mode cipher at `λ` bits: keys of `κ` bits (the PRF's), messages
`Y^{≤ℓ}`: sequences of at most `ℓ` blocks of `m` bits (words of `j · m` bits, `j ≤ ℓ`). -/
def params (secBits keyLen outLen maxBlocks : ℕ) : Cipher.Params :=
  { secBits := secBits, keyLen := keyLen,
    msgLens := (Finset.range (maxBlocks + 1)).image (· * outLen) }

/-- The parameters of the PRF `F` over `({0,1}^κ, {0,1}^n, {0,1}^m)` at `λ'` bits. -/
def prfParams (secBits keyLen blockLen outLen : ℕ) : PRF.Params :=
  { secBits := secBits, keyLen := keyLen, inLen := blockLen, outLen := outLen }

theorem isMsg_params {secBits keyLen outLen maxBlocks : ℕ} {msg : List Bool} :
    Cipher.IsMsg (params secBits keyLen outLen maxBlocks) msg ↔
      ∃ j ≤ maxBlocks, msg.length = j * outLen := by
  simp only [Cipher.IsMsg, HasLen, params, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, h.symm⟩
  · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, h.symm⟩

theorem blocks_of_isMsg {secBits keyLen outLen maxBlocks : ℕ} {msg : List Bool}
    (h : Cipher.IsMsg (params secBits keyLen outLen maxBlocks) msg) :
    blocks outLen msg ≤ maxBlocks ∧ blocks outLen msg * outLen = msg.length := by
  obtain ⟨j, hj, hl⟩ := isMsg_params.mp h
  unfold blocks
  rcases Nat.eq_zero_or_pos outLen with h0 | hpos
  · subst h0; simp at hl; simp [hl]
  · rw [hl, Nat.mul_div_cancel _ hpos]; exact ⟨hj, rfl⟩

/-- **The laws of randomized counter mode.** On every key of `κ` bits, `E(k, m)` (for messages)
has the law `encLaw` with `g = F(k, ·)`, and `D(k, (x, c))` (for `x` of `n` bits and `c` of a
message's length) the law `decLaw`. -/
def IsCTRImpl (p : Cipher.Params) (pF : PRF.Params) (f : Impl PRF.sig) (impl : Impl Cipher.sig) :
    Prop :=
  ∀ k : List Bool, k.length = p.keyLen →
    (∀ msg, Cipher.IsMsg p msg →
      Cipher.enc p impl k msg = encLaw pF.inLen pF.outLen (PRF.eval pF f k) msg) ∧
    (∀ x c : List Bool, x.length = pF.inLen → Cipher.IsMsg p c →
      Cipher.dec p impl k (encodeTuple [x, c]) = decLaw pF.inLen pF.outLen (PRF.eval pF f k) x c)

theorem padW_det {n m : ℕ} (g : List Bool → PMF (List Bool)) (hg : PRFMAC.DetFun n m g)
    (x : List Bool) : ∀ k i : ℕ, ∃ pad, pad.length = k * m ∧ padW n g x i k = PMF.pure pad
  | 0, i => ⟨[], by simp, rfl⟩
  | k + 1, i => by
    obtain ⟨y, hy, hgy⟩ := hg (ctrW n x i) (PRF.funWord_length _)
    obtain ⟨pad, hp, hpad⟩ := padW_det g hg x k (i + 1)
    refine ⟨y ++ pad, by simp [hy, hp]; ring, ?_⟩
    rw [padW, hgy, PMF.pure_bind, hpad, PMF.pure_map]

/-- `F(k, ·)` of a well-formed deterministic PRF is a deterministic function. -/
theorem detFun_eval (pF : PRF.Params) (f : Impl PRF.sig) (hWF : PRF.WellFormed pF f)
    (hdet : ∀ k x, ∃ y, PRF.eval pF f k x = PMF.pure y) (k : List Bool)
    (hk : k.length = pF.keyLen) : PRFMAC.DetFun pF.inLen pF.outLen (PRF.eval pF f k) := by
  intro x hx
  obtain ⟨y, hy⟩ := hdet k x
  exact ⟨y, hWF k x hk hx y (by rw [hy]; exact (PMF.mem_support_pure_iff _ _).mpr rfl), hy⟩

/-- **Correctness**: an implementation with the laws of counter mode of a well-formed
deterministic PRF is correct. -/
theorem correct_of_isCTRImpl (p : Cipher.Params) (pF : PRF.Params) (f : Impl PRF.sig)
    (impl : Impl Cipher.sig) (h : IsCTRImpl p pF f impl) (hWF : PRF.WellFormed pF f)
    (hdet : ∀ k x, ∃ y, PRF.eval pF f k x = PMF.pure y) (hkey : p.keyLen = pF.keyLen) :
    Cipher.Correct p impl := by
  intro k msg hk hm
  have hg := detFun_eval pF f hWF hdet k (hk.trans hkey)
  unfold Cipher.decryptLaw
  rw [(h k hk).1 msg hm, encLaw, PMF.bind_bind]
  have e : ∀ x ∈ (uniformWord pF.inLen).support,
      ((padW pF.inLen (PRF.eval pF f k) x 0 (blocks pF.outLen msg)).map fun pad =>
        encodeTuple [x, xorWord msg pad]).bind (Cipher.dec p impl k) = PMF.pure msg := by
    intro x hx
    have hxl := BitString.length_of_mem_support_uniformList hx
    obtain ⟨pad, -, hpad⟩ := padW_det _ hg x (blocks pF.outLen msg) 0
    have hc : Cipher.IsMsg p (xorWord msg pad) := by
      unfold Cipher.IsMsg HasLen; rw [length_xorWord]; exact hm
    rw [hpad, PMF.pure_map, PMF.pure_bind, (h k hk).2 x _ hxl hc, decLaw,
      show blocks pF.outLen (xorWord msg pad) = blocks pF.outLen msg by
        simp [blocks, length_xorWord], hpad, PMF.pure_map, xorWord_xorWord_right]
  rw [Probability.PMF.bind_congr_on_support _ _ _ e, PMF.bind_const]
  exact PMF.pure_apply_self msg

/-! ### The reduction and the bound -/

/-- **The law of the PRF adversary** `B_b` of `A` (the book's `B` for the fixed bit `b`):
against the PRF challenger answering with any deterministic function `g : {0,1}^n → {0,1}^m`,
`B_b` outputs `[true]` with the probability that `A` outputs `[true]` against the counter-mode
challenger of Experiment `b` built on `g`. (`B_b` relays `A`'s queries `(m₀, m₁)`: it draws
`x ←R {0,1}^n`, queries `x, x + 1, …` and answers `(x, m_b ⊕ g(x) ‖ g(x + 1) ‖ …)`.) -/
def ReductionLaw (p : Cipher.Params) (pF : PRF.Params) (A : Machine 1) (b : Bool) (B : Machine 1) :
    Prop :=
  ∀ g, PRFMAC.DetFun pF.inLen pF.outLen g →
    (B.runWith (PRF.evalOracle pF.inLen g) (PRF.paramsWord pF) ()).toOuterMeasure
        {x | x.1 = [true]} =
      (A.runWith (CPACipher.cpaOracle p (encLaw pF.inLen pF.outLen g) b) (Cipher.paramsWord p)
        ()).toOuterMeasure {x | x.1 = [true]}

/-- `PRFadv[B, F]` as a signed difference. -/
noncomputable def prfAdv (pF : PRF.Params) (f : Impl PRF.sig) (B : Machine 1) : ℝ :=
  outputsOne (PRF.prfExp pF (PRF.realFun pF f) B) - outputsOne (PRF.prfExp pF (PRF.idealFun pF) B)

theorem outputsOne_real (p : Cipher.Params) (pF : PRF.Params) (f : Impl PRF.sig)
    (impl : Impl Cipher.sig) (h : IsCTRImpl p pF f impl) (hWF : PRF.WellFormed pF f)
    (hdet : ∀ k x, ∃ y, PRF.eval pF f k x = PMF.pure y) (hkey : p.keyLen = pF.keyLen)
    (A : Machine 1) (b : Bool) (B : Machine 1) (hB : ReductionLaw p pF A b B) :
    outputsOne (CPACipher.cpaExp p (Cipher.enc p impl) b A) =
      outputsOne (PRF.prfExp pF (PRF.realFun pF f) B) := by
  unfold outputsOne prob CPACipher.cpaExp PRF.prfExp PRF.realFun
  congr 1
  rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, hkey]
  refine tsum_congr fun k => ?_
  by_cases hk : k ∈ (uniformWord pF.keyLen).support
  · have hkl := BitString.length_of_mem_support_uniformList hk
    rw [Function.comp_apply, hB _ (detFun_eval pF f hWF hdet k hkl)]
    have e : CPACipher.cpaOracle p (Cipher.enc p impl k) b =
        CPACipher.cpaOracle p (encLaw pF.inLen pF.outLen (PRF.eval pF f k)) b := by
      funext q u
      unfold CPACipher.cpaOracle
      rcases hq : CPACipher.lorPair p b q.2 with _ | msg
      · rfl
      · simp only
        rw [(h k (hkl.trans hkey.symm)).1 msg (isMsg_of_lorPair hq)]
    rw [e]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hk, zero_mul, zero_mul]

theorem outputsOne_ideal (p : Cipher.Params) (pF : PRF.Params) (A : Machine 1) (b : Bool)
    (B : Machine 1) (hB : ReductionLaw p pF A b B) :
    outputsOne (PRF.prfExp pF (PRF.idealFun pF) B) =
      ((game1 p pF.inLen pF.outLen b (A.machine.runOracle A.time (Cipher.paramsWord p))).toOuterMeasure
        {x | x.1 = [true]}).toReal := by
  unfold outputsOne prob PRF.prfExp PRF.idealFun game1
  congr 1
  rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun F => ?_
  rw [Function.comp_apply]
  have := hB (PRF.applyFun F) (fun x _ => ⟨_, PRF.funWord_length _, rfl⟩)
  exact congrArg (fun t => _ * t) this

/-- **The bound of Theorem 5.3** (Boneh–Shoup (5.14) with the two wrappers `B₀, B₁`):
`CPAadv[A, E] ≤ PRFadv[B₀, F] + PRFadv[B₁, F] + 2 · C(T, 2) · (2ℓ − 1) / 2^n` with `T = A.time`
(the clock bounds the number of queries; `2 · C(T, 2) · (2ℓ − 1) ≤ 2T²ℓ`). -/
theorem cpaAdv_le (p : Cipher.Params) (pF : PRF.Params) (f : Impl PRF.sig)
    (impl : Impl Cipher.sig) (h : IsCTRImpl p pF f impl) (hWF : PRF.WellFormed pF f)
    (hdet : ∀ k x, ∃ y, PRF.eval pF f k x = PMF.pure y) (hkey : p.keyLen = pF.keyLen)
    (ℓ : ℕ) (hℓ : ℓ ≤ 2 ^ pF.inLen)
    (hv : ∀ msg, Cipher.IsMsg p msg → blocks pF.outLen msg ≤ ℓ)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → blocks pF.outLen msg * pF.outLen = msg.length)
    (A : Machine 1) (B : Bool → Machine 1) (hB : ∀ b, ReductionLaw p pF A b (B b)) :
    |outputsOne (CPACipher.cpaExp p (Cipher.enc p impl) false A) -
        outputsOne (CPACipher.cpaExp p (Cipher.enc p impl) true A)| ≤
      |prfAdv pF f (B false)| + |prfAdv pF f (B true)| +
        2 * ((A.time.choose 2 * (2 * ℓ - 1) : ℕ) / 2 ^ pF.inLen : ℝ) := by
  have hQ : (A.machine.runOracle A.time (Cipher.paramsWord p)).IsQueryBounded A.time :=
    (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1
  have hc := game1_diff_le p pF.inLen pF.outLen ℓ hℓ hv hmsg _ hQ
  rw [← outputsOne_ideal p pF A false _ (hB false), ← outputsOne_ideal p pF A true _ (hB true)] at hc
  rw [outputsOne_real p pF f impl h hWF hdet hkey A false _ (hB false),
    outputsOne_real p pF f impl h hWF hdet hkey A true _ (hB true)]
  unfold prfAdv
  rw [abs_le] at hc ⊢
  have a0 := abs_le.mp (le_refl |outputsOne (PRF.prfExp pF (PRF.realFun pF f) (B false)) -
    outputsOne (PRF.prfExp pF (PRF.idealFun pF) (B false))|)
  have a1 := abs_le.mp (le_refl |outputsOne (PRF.prfExp pF (PRF.realFun pF f) (B true)) -
    outputsOne (PRF.prfExp pF (PRF.idealFun pF) (B true))|)
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, hc.1, hc.2]


/-! ### Bits -/

theorem outputsOne_mem {σ : Type} (μ : PMF (List Bool × σ)) :
    0 ≤ outputsOne μ ∧ outputsOne μ ≤ 1 := by
  unfold outputsOne prob
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h := Probability.PMF.toOuterMeasure_le_one μ {x | x.1 = [true]}
  have := ENNReal.toReal_mono ENNReal.one_ne_top h
  simpa using this

theorem two_mul_choose_two_le (T : ℕ) : 2 * T.choose 2 ≤ T * T := by
  rw [Nat.choose_two_right]
  calc 2 * (T * (T - 1) / 2) ≤ T * (T - 1) := Nat.mul_div_le _ _
    _ ≤ T * T := Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-- **Theorem 5.3, given the reduction.** If `F` is well formed, deterministic and secure with
`λ'` bits, and every CPA adversary `A` has PRF adversaries `B₀, B₁` with the reduction law and
`cost B_b ≤ R · cost A`, then the counter-mode cipher is CPA secure with `λ` bits as soon as
`2^(λ + 4) · R ≤ 2^λ'` and `2^(4λ + 15) · ℓ² ≤ 2^(2n)`. -/
theorem cpaSecure_of_reduction (p : Cipher.Params) (pF : PRF.Params) (f : Impl PRF.sig)
    (impl : Impl Cipher.sig) (h : IsCTRImpl p pF f impl) (hWF : PRF.WellFormed pF f)
    (hdet : ∀ k x, ∃ y, PRF.eval pF f k x = PMF.pure y) (hSec : PRF.Secure pF f)
    (hkey : p.keyLen = pF.keyLen) (ℓ : ℕ)
    (hv : ∀ msg, Cipher.IsMsg p msg → blocks pF.outLen msg ≤ ℓ)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → blocks pF.outLen msg * pF.outLen = msg.length)
    (R : ℕ) (hR : 2 ^ (p.secBits + 4) * R ≤ 2 ^ pF.secBits)
    (hn : 2 ^ (4 * p.secBits + 15) * ℓ ^ 2 ≤ 2 ^ (2 * pF.inLen))
    (hred : ∀ A : Machine 1, ∃ B : Bool → Machine 1,
      (∀ b, ReductionLaw p pF A b (B b)) ∧ ∀ b, (B b).cost ≤ R * A.cost) :
    CPACipher.CPASecure p impl := by
  intro A
  obtain ⟨B, hB, hc⟩ := hred A
  have hℓ : ℓ ≤ 2 ^ pF.inLen := by
    have h1 : ℓ ^ 2 ≤ (2 ^ pF.inLen) ^ 2 := by
      rw [← pow_mul, mul_comm]
      exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hn
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h1
  have hadv := cpaAdv_le p pF f impl h hWF hdet hkey ℓ hℓ hv hmsg A B hB
  set d := outputsOne (CPACipher.cpaExp p (Cipher.enc p impl) false A) -
    outputsOne (CPACipher.cpaExp p (Cipher.enc p impl) true A) with hd
  set a₀ := prfAdv pF f (B false)
  set a₁ := prfAdv pF f (B true)
  set s := 2 * ((A.time.choose 2 * (2 * ℓ - 1) : ℕ) / 2 ^ pF.inLen : ℝ)
  set c : ℝ := (A.cost : ℝ) with hcdef
  set Λ : ℝ := (2 : ℝ) ^ p.secBits with hΛ
  set Nn : ℝ := (2 : ℝ) ^ pF.inLen with hNn
  set L : ℝ := (ℓ : ℝ)
  have hΛpos : 0 < Λ := by positivity
  have hNpos : 0 < Nn := by positivity
  have hc1 : (1 : ℝ) ≤ c := by rw [hcdef]; exact_mod_cast Machine.one_le_cost A
  have hd1 : |d| ≤ 1 := by
    have h0 := outputsOne_mem (CPACipher.cpaExp p (Cipher.enc p impl) false A)
    have h1 := outputsOne_mem (CPACipher.cpaExp p (Cipher.enc p impl) true A)
    rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  unfold IndistBits
  rw [← hd, ← hΛ, ← hcdef]
  by_cases hbig : 9 * Λ ≤ c
  · have : d ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg d) hd1
    nlinarith
  push Not at hbig
  -- the PRF terms: `16 · 2^λ · a_b² ≤ c`
  have hRpos : (0 : ℝ) < R := by
    have h1 : 1 ≤ (B false).cost := Machine.one_le_cost _
    have : 0 < R * A.cost := lt_of_lt_of_le h1 (hc false)
    exact_mod_cast Nat.pos_of_mul_pos_right this
  have hR' : 16 * Λ * R ≤ (2 : ℝ) ^ pF.secBits := by
    have := (Nat.cast_le (α := ℝ)).mpr hR
    push_cast at this
    rw [pow_add] at this
    rw [hΛ]; linarith
  have hab : ∀ b, 9 * Λ * (prfAdv pF f (B b)) ^ 2 ≤ c := by
    intro b
    have h1 := hSec (B b)
    unfold IndistBits at h1
    have h2 : (2 : ℝ) ^ pF.secBits * (prfAdv pF f (B b)) ^ 2 ≤ R * c := by
      refine h1.trans ?_
      rw [hcdef]; exact_mod_cast hc b
    have h3 : 16 * Λ * (prfAdv pF f (B b)) ^ 2 * R ≤ c * R := by
      have := mul_le_mul_of_nonneg_right hR' (sq_nonneg (prfAdv pF f (B b)))
      nlinarith
    have h4 := le_of_mul_le_mul_right h3 hRpos
    nlinarith [sq_nonneg (prfAdv pF f (B b))]
  -- the overlap term: `9 · 2^λ · s² ≤ c`
  have hT : (A.time : ℝ) ≤ c := by rw [hcdef]; exact_mod_cast Nat.le_add_right _ _
  have hs0 : 0 ≤ s := by positivity
  have hs : s ≤ 2 * c ^ 2 * L / Nn := by
    have h1 : (A.time.choose 2 * (2 * ℓ - 1) : ℕ) ≤ A.time * A.time * ℓ := by
      have := two_mul_choose_two_le A.time
      calc A.time.choose 2 * (2 * ℓ - 1) ≤ A.time.choose 2 * (2 * ℓ) :=
            Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 2 * A.time.choose 2 * ℓ := by ring
        _ ≤ A.time * A.time * ℓ := Nat.mul_le_mul_right _ this
    have h2 : ((A.time.choose 2 * (2 * ℓ - 1) : ℕ) : ℝ) ≤ c ^ 2 * L := by
      have h1' : ((A.time.choose 2 * (2 * ℓ - 1) : ℕ) : ℝ) ≤ ((A.time * A.time * ℓ : ℕ) : ℝ) :=
        by exact_mod_cast h1
      have hT0 : (0 : ℝ) ≤ A.time := Nat.cast_nonneg _
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      refine h1'.trans ?_
      push_cast
      have := mul_le_mul hT hT hT0 (by linarith)
      nlinarith
    show 2 * (((A.time.choose 2 * (2 * ℓ - 1) : ℕ) : ℝ) / Nn) ≤ 2 * c ^ 2 * L / Nn
    rw [show 2 * c ^ 2 * L / Nn = 2 * ((c ^ 2 * L) / Nn) by ring]
    gcongr
  have hn' : 32768 * Λ ^ 4 * L ^ 2 ≤ Nn ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).mpr hn
    push_cast at this
    rw [hΛ, hNn, ← pow_mul, ← pow_mul]
    rw [pow_add, show 4 * p.secBits = p.secBits * 4 by ring,
      show 2 * pF.inLen = pF.inLen * 2 by ring] at this
    norm_num at this ⊢
    linarith
  have hc3 : c ^ 3 ≤ 729 * Λ ^ 3 := by
    have := pow_le_pow_left₀ (by linarith) hbig.le 3
    nlinarith
  have hkey3 : 36 * Λ * c ^ 3 * L ^ 2 ≤ Nn ^ 2 := by
    have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
    have : 36 * Λ * c ^ 3 * L ^ 2 ≤ 36 * Λ * (729 * Λ ^ 3) * L ^ 2 := by gcongr
    nlinarith [pow_pos hΛpos 4]
  have hss : 9 * Λ * s ^ 2 ≤ c := by
    have h1 : s ^ 2 ≤ (2 * c ^ 2 * L / Nn) ^ 2 := pow_le_pow_left₀ hs0 hs 2
    have h2 : 9 * Λ * (2 * c ^ 2 * L / Nn) ^ 2 = c * (36 * Λ * c ^ 3 * L ^ 2) / Nn ^ 2 := by
      field_simp; ring
    have h3 : c * (36 * Λ * c ^ 3 * L ^ 2) / Nn ^ 2 ≤ c := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc 9 * Λ * s ^ 2 ≤ 9 * Λ * (2 * c ^ 2 * L / Nn) ^ 2 := by gcongr
      _ ≤ c := h2 ▸ h3
  have hsq : d ^ 2 ≤ 3 * (a₀ ^ 2 + a₁ ^ 2 + s ^ 2) := by
    have h1 : d ^ 2 ≤ (|a₀| + |a₁| + s) ^ 2 := by
      rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg d) hadv 2
    nlinarith [sq_abs a₀, sq_abs a₁, sq_nonneg (|a₀| - |a₁|), sq_nonneg (|a₀| - s),
      sq_nonneg (|a₁| - s)]
  have h0 := hab false
  have h1 := hab true
  nlinarith


/-! ### At the parameters of Theorem 5.3 -/

/-- **Theorem 5.3 at the parameters `params λ κ m ℓ`, `prfParams λ' κ n m`, given the
reduction.** -/
theorem secure_params (secBits secBits' keyLen blockLen outLen maxBlocks : ℕ) (f : Impl PRF.sig)
    (impl : Impl Cipher.sig)
    (h : IsCTRImpl (params secBits keyLen outLen maxBlocks)
      (prfParams secBits' keyLen blockLen outLen) f impl)
    (hWF : PRF.WellFormed (prfParams secBits' keyLen blockLen outLen) f)
    (hdet : ∀ k x, ∃ y, PRF.eval (prfParams secBits' keyLen blockLen outLen) f k x = PMF.pure y)
    (hSec : PRF.Secure (prfParams secBits' keyLen blockLen outLen) f) (R : ℕ)
    (hR : 2 ^ (secBits + 4) * R ≤ 2 ^ secBits')
    (hn : 2 ^ (4 * secBits + 15) * maxBlocks ^ 2 ≤ 2 ^ (2 * blockLen))
    (hred : ∀ A : Machine 1, ∃ B : Bool → Machine 1,
      (∀ b, ReductionLaw (params secBits keyLen outLen maxBlocks)
        (prfParams secBits' keyLen blockLen outLen) A b (B b)) ∧ ∀ b, (B b).cost ≤ R * A.cost) :
    CPACipher.CPASecure (params secBits keyLen outLen maxBlocks) impl :=
  cpaSecure_of_reduction _ _ f impl h hWF hdet hSec rfl maxBlocks
    (fun _ hm => (blocks_of_isMsg hm).1) (fun _ hm => (blocks_of_isMsg hm).2) R hR hn hred

/-- Correctness at the parameters of Theorem 5.3. -/
theorem correct_params (secBits secBits' keyLen blockLen outLen maxBlocks : ℕ) (f : Impl PRF.sig)
    (impl : Impl Cipher.sig)
    (h : IsCTRImpl (params secBits keyLen outLen maxBlocks)
      (prfParams secBits' keyLen blockLen outLen) f impl)
    (hWF : PRF.WellFormed (prfParams secBits' keyLen blockLen outLen) f)
    (hdet : ∀ k x, ∃ y, PRF.eval (prfParams secBits' keyLen blockLen outLen) f k x = PMF.pure y) :
    Cipher.Correct (params secBits keyLen outLen maxBlocks) impl :=
  correct_of_isCTRImpl _ _ f impl h hWF hdet rfl

/-- **(5.14) at the parameters of Theorem 5.3.** -/
theorem cpaAdv_le_params (secBits secBits' keyLen blockLen outLen maxBlocks : ℕ)
    (f : Impl PRF.sig) (impl : Impl Cipher.sig)
    (h : IsCTRImpl (params secBits keyLen outLen maxBlocks)
      (prfParams secBits' keyLen blockLen outLen) f impl)
    (hWF : PRF.WellFormed (prfParams secBits' keyLen blockLen outLen) f)
    (hdet : ∀ k x, ∃ y, PRF.eval (prfParams secBits' keyLen blockLen outLen) f k x = PMF.pure y)
    (hℓ : maxBlocks ≤ 2 ^ blockLen) (A : Machine 1) (B : Bool → Machine 1)
    (hB : ∀ b, ReductionLaw (params secBits keyLen outLen maxBlocks)
      (prfParams secBits' keyLen blockLen outLen) A b (B b)) :
    |outputsOne (CPACipher.cpaExp (params secBits keyLen outLen maxBlocks)
        (Cipher.enc (params secBits keyLen outLen maxBlocks) impl) false A) -
      outputsOne (CPACipher.cpaExp (params secBits keyLen outLen maxBlocks)
        (Cipher.enc (params secBits keyLen outLen maxBlocks) impl) true A)| ≤
      |prfAdv (prfParams secBits' keyLen blockLen outLen) f (B false)| +
        |prfAdv (prfParams secBits' keyLen blockLen outLen) f (B true)| +
        2 * ((A.time.choose 2 * (2 * maxBlocks - 1) : ℕ) / 2 ^ blockLen : ℝ) :=
  cpaAdv_le _ _ f impl h hWF hdet rfl maxBlocks hℓ (fun _ hm => (blocks_of_isMsg hm).1)
    (fun _ hm => (blocks_of_isMsg hm).2) A B hB

/-! ### Sanity -/

/-- The message space contains the messages of `j ≤ ℓ` blocks (e.g. `0^{ℓ·m}`), so it is not
empty and the game is not vacuous. -/
theorem isMsg_params_replicate (secBits keyLen outLen maxBlocks j : ℕ) (hj : j ≤ maxBlocks) :
    Cipher.IsMsg (params secBits keyLen outLen maxBlocks) (List.replicate (j * outLen) false) :=
  isMsg_params.mpr ⟨j, hj, List.length_replicate⟩

/-- The overlap term is at most the book's `2Q²ℓ/N`. -/
theorem overlap_le_book (Q ℓ n : ℕ) :
    2 * ((Q.choose 2 * (2 * ℓ - 1) : ℕ) / 2 ^ n : ℝ) ≤ 2 * (Q : ℝ) ^ 2 * ℓ / 2 ^ n := by
  have h1 : Q.choose 2 * (2 * ℓ - 1) ≤ Q * Q * ℓ := by
    have := two_mul_choose_two_le Q
    calc Q.choose 2 * (2 * ℓ - 1) ≤ Q.choose 2 * (2 * ℓ) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = 2 * Q.choose 2 * ℓ := by ring
      _ ≤ Q * Q * ℓ := Nat.mul_le_mul_right _ this
  have h2 : ((Q.choose 2 * (2 * ℓ - 1) : ℕ) : ℝ) ≤ (Q : ℝ) ^ 2 * ℓ := by
    have : ((Q.choose 2 * (2 * ℓ - 1) : ℕ) : ℝ) ≤ ((Q * Q * ℓ : ℕ) : ℝ) := by exact_mod_cast h1
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  rw [show 2 * (Q : ℝ) ^ 2 * ℓ / 2 ^ n = 2 * ((Q : ℝ) ^ 2 * ℓ / 2 ^ n) by ring]
  gcongr

end Foundations.CTR
