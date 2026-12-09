import Definitions.Def_Foundations_BlockCipher
import Definitions.Def_Foundations_PRFMAC_Machines
import Definitions.Def_Foundations_InlineRelay
import CslibFrontier.Languages.Probabilistic.RandomPermutation
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Languages.Probabilistic.Oracle.Codec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds

/-!
# The PRF switching lemma and "a secure block cipher is a secure PRF"

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 4.4.3:

* **Attack Game 4.3 / Theorem 4.6** (p. 135): an adversary making at most `Q` queries
  distinguishes `f ←R Perms[X]` from `f ←R Funs[X, X]` with advantage `PFadv ≤ Q²/2N`, `N = |X|`;
* **Theorem 4.4** (PRF switching lemma, p. 134): for a block cipher `E` over `(K, X)`,
  `|BCadv[A, E] − PRFadv[A, E]| ≤ Q²/2N`;
* **Corollary 4.5** (p. 135): for super-poly `N`, `E` is a secure block cipher iff it is a secure
  PRF.

This file proves them for the primitives `Foundations.BlockCipher` (`Def_Foundations_BlockCipher`)
and `Foundations.PRF` (`Def_Foundations_PRF`) with `X = Y = {0,1}^n` (`n = blockLen`), for
**every** implementation.

## Main results

* `switching` (**Theorem 4.6 on machines**): for every `A : Machine 1`, every input word `w` and
  every `n`,
  `|Pr[A(w) → 1 | f ←R Perms[{0,1}^n]] − Pr[A(w) → 1 | f ←R Funs[{0,1}^n, {0,1}^n]]| ≤ C(T, 2)/2^n`
  with `T = A.time` (`game`, `permLaw`, `funLaw`). The clock bounds the number of queries
  (cslib-frontier's `query_bounds_runOracle`), and `C(T, 2)/2^n ≤ T²/2N`. Proof: the word program
  of `A` is read as a program over typed queries `{0,1}^n → {0,1}^n` (`OracleCodec.adapt` along
  `codec n`; `evalOracle_eq`: the challenger answering `f` is the codec's word oracle of `f`), its
  private coins are fixed (`ProbOracleComp.fixCoins`, `table_bind_interpret_eq_coinLaw_bind`),
  each coin-fixed program is bounded by cslib-frontier's switching lemma
  `RandomPermutation.abs_sub_uniformPerm_uniformFunc_le` (identical until bad, `Q.choose 2 / |α|`),
  and the bounds are averaged over the coins (`abs_bind_sub_le`).
* `switching_lemma` (**Theorem 4.4**): for every block cipher implementation, adversary and input
  word, `| |p₀ − p_perm| − |p₀ − p_fun| | ≤ C(T, 2)/2^n`, where `p₀` is the probability against
  `f = E(k, ·)`.
* `prfImpl`, `eval_prfImpl`, `cost_prfImpl_le`, `wellFormed_prfImpl`: **the PRF `F := E`** of a
  block cipher implementation as an `Impl PRF.sig`: the fixed machine `prep` rewrites the
  parameter word (`encodeTuple [pwF, k, x] ↦ encodeTuple [pwE, k, x]`), then `E`'s machine runs
  (`Machine.andThenLin`); `F(k, x) = E(k, x)` on keys and blocks, deterministic,
  `PRF.cost ≤ prfC · BlockCipher.cost`, well formed if `E` is correct.
* `red`, `outputsOne_game_red`, `cost_relay_le`: **the reduction** `B` is `A` itself, run on the
  parameter word of the other primitive (the two primitives encode their parameters differently:
  `(1^λ, 1^κ, 1^n)` versus `(1^λ, 1^κ, 1^n, 1^n)`). It is the relay machine of
  `Def_Foundations_InlineRelay` (`Relay.relay`) with a monitor recording `A`'s output while it has
  at most one bit (`outSpec`): `B` forwards `A`'s queries unchanged, ignores its own input, and
  outputs `[true]` exactly when `A` does. Its cost is at most `relayFactor · cost A`.
* `prf_secure_of_blockCipher` (**Corollary 4.5, ⇒**): if `E` is correct and secure with `λ'`
  bits, every PRF with the laws of `E` is secure with `λ` bits as soon as
  `2^(λ+2) · redC ≤ 2^λ'` and `2λ + 3 ≤ n`.
* `blockCipher_secure_of_prf` (**Corollary 4.5, ⇐**): if a correct `E` has a PRF with its laws
  secure with `λ'` bits, `E` is secure with `λ` bits as soon as `2^(λ+2) · redC' ≤ 2^λ'` and
  `2λ + 3 ≤ n`.
* `blockCipher_prf`: the forward direction with the machines `prfImpl`.

## The bound in bits (`bits_core`)

With `c = cost A`, `a` the advantage of `B` against the assumed primitive and `s` the switching
term, the target advantage is at most `a + s`, so `(a + s)² ≤ 2a² + 2s²`, and it suffices that
`2^(λ+2) a² ≤ c` and `2^(λ+2) s² ≤ c`:

* `2^λ' a² ≤ cost B ≤ redC · c` and `2^(λ+2) · redC ≤ 2^λ'` give `2^(λ+2) a² ≤ c`;
* the number of queries is at most `T = A.time ≤ c`, so `s ≤ C(T, 2)/2^n ≤ c²/2^(n+1)`, and `s ≤ 1`.
  If `c ≥ 2^(λ+2)`, `2^(λ+2) s² ≤ c` since `s ≤ 1`. Otherwise
  `2^(λ+2) s² ≤ 2^λ c⁴ / 2^(2n) ≤ c` iff `2^λ c³ ≤ 2^(2n)`, which holds since
  `c³ < 2^(3λ+6)` and `4λ + 6 ≤ 2n`.

So the PRF (resp. the block cipher) has `min(λ' − 2 − ⌈log₂ redC⌉, ⌊(n − 3)/2⌋)` bits. The second
term is the birthday bound in the squared-advantage measure of `IndistBits`: an adversary of cost
`c` making `c` queries has switching advantage about `c²/2^(n+1)`, and `2^λ · (c²/2^n)² ≤ c` for
all `c` forces `λ ≲ n/2` up to constants (cost `2^(n/2)` already gives a constant advantage).
`redC = relayFactor outSpec |pwF| n` depends only on `λ, κ, n` (it is linear in the length of the
parameter word up to a logarithmic factor, with the large constants of the relay kit).

## Modelling choices

* The book's `Q` (the number of queries) is not a separate parameter: an adversary's queries are
  bounded by its clock, so `Q ≤ A.time ≤ cost A` and Theorem 4.6 is stated with `C(A.time, 2)`.
* The book's reduction for Corollary 4.5 is the identity (`B = A`). Here the two experiments give
  the adversary different parameter words, so `B` is `A` run on the other word (`red`); the
  advantages are equal (`outputsOne_game_red`), and the cost factor `redC` enters the bits.
* `F := E` is a separate implementation of `PRF.sig` (`prfImpl`) since the PRF's algorithm
  receives the PRF's parameter word; the corollary's statements accept every PRF implementation
  with the laws of `E` on keys and blocks.
-/

namespace Foundations.PRPSwitch

open SigabaNeo Cslib
open scoped ENNReal

/-! ### Theorem 4.6 on machines -/

/-- The codec of `n`-bit blocks on the single channel. -/
def codec (n : ℕ) : OracleCodec (Fin 1) (BitString n) (fun _ => BitString n) :=
  (OracleCodec.withOp (Fin 1) (OracleCodec.bitString n)).comap
    (Equiv.uniqueProd (BitString n) (Fin 1)).symm (fun _ => Function.Embedding.refl _)

/-- The word oracle of the deterministic function `f` is the challenger answering `f`. -/
theorem evalOracle_eq (n : ℕ) (f : BitString n → BitString n) :
    PRF.evalOracle n (PRF.applyFun f) =
      (codec n).wordOracle (fun x => (StateT.lift (PMF.pure (f x)) : StateT Unit PMF _)) := by
  funext q s
  rcases q with ⟨o, w⟩
  by_cases hw : w.length = n
  · simp [PRF.evalOracle, hw, OracleCodec.wordOracle, codec, OracleCodec.comap,
      OracleCodec.withOp, OracleCodec.bitString, PRF.applyFun]
    simp [StateT.lift, StateT.map, Functor.map, PRF.funWord]
    rfl
  · simp [PRF.evalOracle, hw, OracleCodec.wordOracle, codec, OracleCodec.comap,
      OracleCodec.withOp, OracleCodec.bitString]
    rfl


/-- The experiment of Attack Game 4.3 with `f ← fLaw` and the input word `w`. -/
noncomputable def game (n : ℕ) (fLaw : PMF (List Bool → PMF (List Bool))) (A : Machine 1)
    (w : List Bool) : PMF (List Bool × Unit) :=
  fLaw.bind fun g => A.runWith (PRF.evalOracle n g) w ()

/-- `f ←R Perms[{0,1}^n]`. -/
noncomputable def permLaw (n : ℕ) : PMF (List Bool → PMF (List Bool)) :=
  (Probability.PMF.uniformOfFintype (BlockCipher.Perms n)).map BlockCipher.applyPerm

/-- `f ←R Funs[{0,1}^n, {0,1}^n]`. -/
noncomputable def funLaw (n : ℕ) : PMF (List Bool → PMF (List Bool)) :=
  (Probability.PMF.uniformOfFintype (PRF.Funs n n)).map PRF.applyFun

/-- The adversary's program on the typed interface. -/
noncomputable def prog (n : ℕ) (A : Machine 1) (w : List Bool) :
    ProbOracleComp (fun _ : BitString n => BitString n) (List Bool) :=
  (codec n).adapt (A.machine.runOracle A.time w)

theorem runWith_applyFun (n : ℕ) (A : Machine 1) (w : List Bool) (f : BitString n → BitString n) :
    A.runWith (PRF.evalOracle n (PRF.applyFun f)) w () =
      (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (f x))
        (prog n A w)).map (·, ()) := by
  rw [evalOracle_eq, Machine.runWith, ← OracleCodec.runWith_adapt, ProbOracleComp.runWith_lift]
  rfl

theorem game_perm (n : ℕ) (A : Machine 1) (w : List Bool) :
    game n (permLaw n) A w =
      ((ProbOracleComp.coinLaw (prog n A w)).bind fun ω =>
        (Probability.PMF.uniformOfFintype (BlockCipher.Perms n)).bind fun σ =>
          OracleComp.interpret (fun x => PMF.pure (σ x))
            (ProbOracleComp.fixCoins (prog n A w) ω)).map (·, ()) := by
  rw [← ProbOracleComp.table_bind_interpret_eq_coinLaw_bind]
  rw [game, permLaw, PMF.bind_map, PMF.map_bind]
  congr 1
  funext σ
  exact runWith_applyFun n A w σ

theorem game_fun (n : ℕ) (A : Machine 1) (w : List Bool) :
    game n (funLaw n) A w =
      ((ProbOracleComp.coinLaw (prog n A w)).bind fun ω =>
        (Probability.PMF.uniformOfFintype (PRF.Funs n n)).bind fun f =>
          OracleComp.interpret (fun x => PMF.pure (f x))
            (ProbOracleComp.fixCoins (prog n A w) ω)).map (·, ()) := by
  rw [← ProbOracleComp.table_bind_interpret_eq_coinLaw_bind]
  rw [game, funLaw, PMF.bind_map, PMF.map_bind]
  congr 1
  funext f
  exact runWith_applyFun n A w f


/-- The probability of outputting `1`, for a run with the trivial state. -/
theorem outputsOne_map (Y : PMF (List Bool)) :
    outputsOne (Y.map fun y => (y, ())) = (Y [true]).toReal := by
  unfold outputsOne prob
  rw [PMF.toOuterMeasure_map_apply]
  have : (fun y : List Bool => (y, ())) ⁻¹' {x : List Bool × Unit | x.1 = [true]} = {[true]} := by
    ext y; simp
  rw [this, PMF.toOuterMeasure_apply_singleton]

/-- **Averaging.** Two mixtures over the same law whose components are within `B` of each other
at `x` are within `B` of each other at `x`. -/
theorem abs_bind_sub_le {ι β : Type} (μ : PMF ι) (a b : ι → PMF β) (x : β) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i, |(a i x).toReal - (b i x).toReal| ≤ B) :
    |((μ.bind a) x).toReal - ((μ.bind b) x).toReal| ≤ B := by
  have key : ∀ a b : ι → PMF β, (∀ i, (a i x).toReal ≤ (b i x).toReal + B) →
      ((μ.bind a) x).toReal ≤ ((μ.bind b) x).toReal + B := by
    intro a b h
    have h1 : ∀ i, a i x ≤ b i x + ENNReal.ofReal B := by
      intro i
      have ha : a i x ≠ ⊤ := PMF.apply_ne_top _ _
      have hb : b i x ≠ ⊤ := PMF.apply_ne_top _ _
      rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg hB]
      exact ENNReal.ofReal_le_ofReal (h i)
    have h2 : (μ.bind a) x ≤ (μ.bind b) x + ENNReal.ofReal B := by
      rw [PMF.bind_apply, PMF.bind_apply]
      calc ∑' i, μ i * a i x ≤ ∑' i, μ i * (b i x + ENNReal.ofReal B) :=
            tsum_le_tsum fun i => by gcongr; exact h1 i
        _ = ∑' i, μ i * b i x + ENNReal.ofReal B := by
            simp only [mul_add]
            rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have hne : (μ.bind b) x + ENNReal.ofReal B ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩
    have := ENNReal.toReal_mono hne h2
    rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hB] at this
  rw [abs_le]
  constructor
  · have := key b a fun i => by have := h i; rw [abs_le] at this; linarith
    linarith
  · have := key a b fun i => by have := h i; rw [abs_le] at this; linarith
    linarith

/-- **Theorem 4.6 (Boneh–Shoup), on machines.** An adversary `A : Machine 1` run on any word `w`
against `f ←R Perms[{0,1}^n]` and against `f ←R Funs[{0,1}^n, {0,1}^n]` outputs `1` with
probabilities that differ by at most `C(T, 2) / 2^n`, where `T = A.time` bounds its number of
queries (`query_bounds_runOracle`). -/
theorem switching (n : ℕ) (A : Machine 1) (w : List Bool) :
    |outputsOne (game n (permLaw n) A w) - outputsOne (game n (funLaw n) A w)| ≤
      (A.time.choose 2 : ℝ) / 2 ^ n := by
  rw [game_perm, game_fun, outputsOne_map, outputsOne_map]
  have hQ : (prog n A w).IsQueryBounded A.time :=
    (codec n).isQueryBounded_adapt (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1
  refine abs_bind_sub_le _ _ _ _ _ (by positivity) fun ω => ?_
  have h := RandomPermutation.abs_sub_uniformPerm_uniformFunc_le
    (ProbOracleComp.isQueryBounded_fixCoins hQ ω) PMF.pure [true]
  simp only [PMF.bind_pure] at h
  have hc : (Fintype.card (BitString n) : ℝ) = 2 ^ n := by simp
  rw [hc, ← div_eq_mul_inv] at h
  exact h


/-! ### The block cipher's `E` as a PRF -/

section PRFImpl

open Glue

/-- The block cipher's parameters at `λ` bits. -/
def bcParams (secBits keyLen blockLen : ℕ) : BlockCipher.Params :=
  { secBits := secBits, keyLen := keyLen, blockLen := blockLen }

/-- The PRF's parameters at `λ` bits: `X = Y = {0,1}^n`. -/
def prfParams (secBits keyLen blockLen : ℕ) : PRF.Params :=
  { secBits := secBits, keyLen := keyLen, inLen := blockLen, outLen := blockLen }

variable (secBits secBits' keyLen blockLen : ℕ)

/-- The encoded parameters of the block cipher. -/
def bcPw : List Bool := BlockCipher.paramsWord (bcParams secBits keyLen blockLen)

/-- The encoded parameters of the PRF. -/
def prfPw : List Bool := PRF.paramsWord (prfParams secBits' keyLen blockLen)

/-- The preparation of `F`: `encodeTuple [pwF, k, x] ↦ encodeTuple [pwE, k, x]`. -/
noncomputable def prepF (x : List Bool) : List Bool :=
  encodeTuple [bcPw secBits keyLen blockLen, (decL x).getD 1 [], (decL x).getD 2 []]

/-- The bound on the inputs of the preparation. -/
def prepBound : ℕ := 2 * (prfPw secBits' keyLen blockLen).length + 2 * keyLen + 2 * blockLen + 3

/-- The fixed machine of the preparation. -/
noncomputable def prep : Machine :=
  fixM (prepBound secBits' keyLen blockLen) (prepF secBits keyLen blockLen) []

/-- **The machine of `F`**: the preparation, then the machine of `E`. -/
noncomputable def evalM (G : Machine) : Machine :=
  (prep secBits secBits' keyLen blockLen).andThenLin G

theorem run_evalM (G : Machine) (k x : List Bool) (hk : k.length = keyLen)
    (hx : x.length = blockLen) :
    (evalM secBits secBits' keyLen blockLen G).run
        (encodeTuple [prfPw secBits' keyLen blockLen, k, x]) =
      G.run (encodeTuple [bcPw secBits keyLen blockLen, k, x]) := by
  rw [evalM, Machine.run_andThenLin, prep, run_fixM_of_le _ _
    (by rw [PRFMAC.length_three, prepBound]; omega), PMF.pure_bind, prepF, decL_encodeTuple]
  rfl

/-- **The PRF `F := E`** of a block cipher implementation, at `λ'` bits. -/
noncomputable def prfImpl (impl : Impl BlockCipher.sig) : Impl PRF.sig where
  machine _ := evalM secBits secBits' keyLen blockLen (impl.machine BlockCipher.Alg.enc)
  deterministic _ _ := Carry.deterministic_andThenLin _ _ (deterministic_fixM _ _ _)
    (impl.deterministic BlockCipher.Alg.enc (by simp [BlockCipher.sig]))

/-- `F(k, x) = E(k, x)` on keys and blocks. -/
theorem eval_prfImpl (impl : Impl BlockCipher.sig) (k x : List Bool) (hk : k.length = keyLen)
    (hx : x.length = blockLen) :
    PRF.eval (prfParams secBits' keyLen blockLen) (prfImpl secBits secBits' keyLen blockLen impl)
        k x = BlockCipher.enc (bcParams secBits keyLen blockLen) impl k x := by
  rw [PRF.eval, PRF.evalWith, BlockCipher.enc, out1_eq_map _ _ (by simp [PRF.sig]),
    out1_eq_map _ _ (by simp [BlockCipher.sig])]
  exact congrArg _ (run_evalM secBits secBits' keyLen blockLen _ k x hk hx)

/-- The cost factor of `F`. -/
noncomputable def prfC : ℕ := 500000 * (prep secBits secBits' keyLen blockLen).cost

theorem cost_prfImpl_le (impl : Impl BlockCipher.sig) :
    PRF.cost (prfImpl secBits secBits' keyLen blockLen impl) ≤
      prfC secBits secBits' keyLen blockLen * BlockCipher.cost impl := by
  have h1 := Machine.cost_andThenLin_le_mul (prep secBits secBits' keyLen blockLen)
    (impl.machine BlockCipher.Alg.enc)
  have h2 : (impl.machine BlockCipher.Alg.enc).cost ≤ BlockCipher.cost impl := by
    simp only [Machine.cost, BlockCipher.cost]; omega
  have e : PRF.cost (prfImpl secBits secBits' keyLen blockLen impl) =
      (evalM secBits secBits' keyLen blockLen (impl.machine BlockCipher.Alg.enc)).cost := rfl
  rw [e, prfC, evalM]
  calc _ ≤ 500000 * (prep secBits secBits' keyLen blockLen).cost *
        (impl.machine BlockCipher.Alg.enc).cost := h1
    _ ≤ _ := Nat.mul_le_mul_left _ h2

/-- `F` is well formed when `E` is correct. -/
theorem wellFormed_prfImpl (impl : Impl BlockCipher.sig)
    (hC : BlockCipher.Correct (bcParams secBits keyLen blockLen) impl) :
    PRF.WellFormed (prfParams secBits' keyLen blockLen)
      (prfImpl secBits secBits' keyLen blockLen impl) := by
  intro k x hk hx y hy
  rw [eval_prfImpl secBits secBits' keyLen blockLen impl k x hk hx] at hy
  exact (hC k x hk hx).1 y hy

end PRFImpl


/-! ### The reduction: the adversary on another parameter word -/

section Reduction

open Relay

/-- The word `[true]`, as a word of at most one bit. -/
def oneW : WordLe 1 := ⟨[true], by decide⟩

/-- The relay specification of the reduction: the monitor records the adversary's output while it
has at most one bit; the finisher's own query is empty and its answer ignored; the output is `[true]`
exactly when the recorded output is `[true]`. -/
noncomputable def outSpec : Spec 1 where
  Bf := Unit
  bf0 := ()
  bfStep _ _ := ()
  Ou := Option (WordLe 1)
  ou0 := some ⟨[], by simp⟩
  ouStep := recStep 1
  Hs := Unit
  hs0 := ()
  hsStep _ _ _ := ()
  ch := 0
  qLen := 0
  qWord _ := []
  qWord_le _ := le_rfl
  An := Option (WordLe 1)
  anInit μ := μ.1
  anStep a _ := a
  oLen := 1
  oWord a := if a = some oneW then [true] else []
  oWord_le a := by split_ifs <;> simp

/-- **The reduction** `B`: `A` run on the fixed word `w₀` (`B`'s own input is ignored), its queries
forwarded to `B`'s challenger, its output copied. -/
noncomputable def red (A : Machine 1) (w₀ : List Bool) (La : ℕ) : Machine 1 :=
  relay outSpec A w₀ La

theorem anRun_eq (a : outSpec.An) (w : List Bool) : outSpec.anRun a w = a := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih => exact ih a

theorem oWord_ouRun (w : List Bool) : outSpec.oWord (outSpec.ouRun w) = [true] ↔ w = [true] := by
  have e : outSpec.ouRun w = if h : w.length ≤ 1 then some ⟨w, h⟩ else none := recRun 1 w
  rw [e]
  by_cases hl : w.length ≤ 1
  · simp only [hl, ↓reduceDIte]
    constructor
    · intro h
      by_cases hw : (some ⟨w, hl⟩ : Option (WordLe 1)) = some oneW
      · exact congrArg Subtype.val (Option.some.inj hw)
      · simp only [outSpec, hw, ↓reduceIte] at h
        exact absurd h (by simp)
    · rintro rfl
      rfl
  · simp only [hl, ↓reduceDIte]
    constructor
    · intro h
      simp [outSpec] at h
    · rintro rfl
      simp at hl

/-- **The law of the reduction** against a challenger with a trivial state whose answers have at
most `La` bits: `A` on `w₀`, its output passed through the output automaton. -/
theorem runWith_red (A : Machine 1) (w₀ : List Bool) (La : ℕ)
    (O : Fin 1 × List Bool → StateT Unit PMF (List Bool))
    (hLa : ∀ q s, ∀ r ∈ (O q s).support, r.1.length ≤ La) (x : List Bool) :
    (red A w₀ La).runWith O x () =
      (A.runWith O w₀ ()).map fun r => (outSpec.oWord (outSpec.ouRun r.1), ()) := by
  rw [red, runWith_relay_of_flush outSpec O A w₀ La hLa
    (fun μf _ => PMF.pure (outSpec.oWord μf.1, ())) (fun μf b s => by
      rw [finLaw_unit]
      simp only [anRun_eq]
      exact PMF.map_const _ (outSpec.oWord μf.1, ())) x ()]
  have hs : ProbOracleComp.runWith O (A.machine.runOracle A.time w₀) () =
      (ProbOracleComp.runWith (histO O) (A.machine.runOracle A.time w₀) ((), [])).map
        fun r => (r.1, r.2.1) :=
    runWith_stateMap (histO O) O Prod.fst (fun q s => by
      simp only [histO, PMF.map_comp]; exact (PMF.map_id _).symm)
      (A.machine.runOracle A.time w₀) ((), [])
  rw [Machine.runWith, Machine.runWith, hs, PMF.map_comp, ← PMF.bind_pure_comp]
  rfl

/-- The reduction outputs `1` as often as `A` on `w₀`. -/
theorem outer_red (A : Machine 1) (w₀ : List Bool) (La : ℕ)
    (O : Fin 1 × List Bool → StateT Unit PMF (List Bool))
    (hLa : ∀ q s, ∀ r ∈ (O q s).support, r.1.length ≤ La) (x : List Bool) :
    ((red A w₀ La).runWith O x ()).toOuterMeasure {r | r.1 = [true]} =
      (A.runWith O w₀ ()).toOuterMeasure {r | r.1 = [true]} := by
  rw [runWith_red A w₀ La O hLa x, PMF.toOuterMeasure_map_apply]
  congr 1
  ext r
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact oWord_ouRun r.1

end Reduction


/-- `g` answers blocks with words of at most `n` bits. -/
def ShortFun (n : ℕ) (g : List Bool → PMF (List Bool)) : Prop :=
  ∀ y, y.length = n → ∀ z ∈ (g y).support, z.length ≤ n

theorem evalOracle_short {n : ℕ} {g : List Bool → PMF (List Bool)} (hg : ShortFun n g) :
    ∀ q s, ∀ r ∈ (PRF.evalOracle n g q s).support, r.1.length ≤ n := by
  intro q s r hr
  unfold PRF.evalOracle at hr
  split_ifs at hr with h
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact hg _ h z hz
  · rw [PMF.mem_support_pure_iff] at hr
    subst hr
    simp

/-- **The reduction in the game**: against `f ← fLaw` with short answers, `B` (on any input)
outputs `1` as often as `A` on `w₀`. -/
theorem outputsOne_game_red (n : ℕ) (fLaw : PMF (List Bool → PMF (List Bool)))
    (hf : ∀ g ∈ fLaw.support, ShortFun n g) (A : Machine 1) (w₀ x : List Bool) :
    outputsOne (game n fLaw (red A w₀ n) x) = outputsOne (game n fLaw A w₀) := by
  unfold outputsOne prob game
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  congr 1
  refine tsum_congr fun g => ?_
  by_cases hg : g ∈ fLaw.support
  · rw [outer_red A w₀ n _ (evalOracle_short (hf g hg)) x]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hg, zero_mul, zero_mul]

theorem shortFun_perm (n : ℕ) : ∀ g ∈ (permLaw n).support, ShortFun n g := by
  intro g hg y _ z hz
  obtain ⟨σ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hg
  rw [BlockCipher.applyPerm, PMF.mem_support_pure_iff] at hz
  rw [hz, PRF.funWord_length]

theorem shortFun_fun (n : ℕ) : ∀ g ∈ (funLaw n).support, ShortFun n g := by
  intro g hg y _ z hz
  obtain ⟨F, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hg
  rw [PRF.applyFun, PMF.mem_support_pure_iff] at hz
  rw [hz, PRF.funWord_length]

theorem shortFun_real (p : BlockCipher.Params) (impl : Impl BlockCipher.sig)
    (hC : BlockCipher.Correct p impl) :
    ∀ g ∈ (BlockCipher.realPerm p impl).support, ShortFun p.blockLen g := by
  intro g hg y hy z hz
  obtain ⟨k, hk, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hg
  exact le_of_eq ((hC k y (BitString.length_of_mem_support_uniformList hk) hy).1 z hz)

/-- The challenger only reads `f` on blocks. -/
theorem evalOracle_congr {n : ℕ} {g g' : List Bool → PMF (List Bool)}
    (h : ∀ y, y.length = n → g y = g' y) : PRF.evalOracle n g = PRF.evalOracle n g' := by
  funext q s
  unfold PRF.evalOracle
  split_ifs with hq
  · rw [h _ hq]
  · rfl

/-- Experiment `0` of Attack Game 4.2 for a PRF `F` with the laws of `E` is Game `0` of the proof
of Theorem 4.4 (`f = E(k, ·)`). -/
theorem game_real_congr (n : ℕ) (pB : BlockCipher.Params) (pF : PRF.Params)
    (impl : Impl BlockCipher.sig) (f : Impl PRF.sig) (hk : pF.keyLen = pB.keyLen)
    (hn : pB.blockLen = n)
    (hf : ∀ k x, k.length = pB.keyLen → x.length = pB.blockLen →
      PRF.eval pF f k x = BlockCipher.enc pB impl k x) (A : Machine 1) (w : List Bool) :
    game n (PRF.realFun pF f) A w = game n (BlockCipher.realPerm pB impl) A w := by
  unfold game PRF.realFun BlockCipher.realPerm
  rw [PMF.bind_map, PMF.bind_map, hk]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk' => ?_
  simp only [Function.comp_apply]
  rw [evalOracle_congr fun y hy =>
    hf k y (BitString.length_of_mem_support_uniformList hk') (hn ▸ hy)]

/-! ### Bits of security -/

theorem outer_le_one {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 :=
  (p.toOuterMeasure_mono (t := Set.univ) (Set.subset_univ _)).trans
    (le_of_eq (p.toOuterMeasure_apply_eq_one_iff Set.univ |>.mpr (Set.subset_univ _)))

theorem outputsOne_mem {σ : Type} (r : PMF (List Bool × σ)) :
    0 ≤ outputsOne r ∧ outputsOne r ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact outer_le_one _ _)⟩

/-- `C(T, 2) ≤ T² / 2`. -/
theorem choose_two_le (T : ℕ) : (T.choose 2 : ℝ) ≤ (T : ℝ) ^ 2 / 2 := by
  have h : 2 * T.choose 2 ≤ T * T := by
    rw [Nat.choose_two_right]
    calc 2 * (T * (T - 1) / 2) ≤ T * (T - 1) := Nat.mul_div_le _ _
      _ ≤ T * T := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h' : (2 : ℝ) * T.choose 2 ≤ T * T := by exact_mod_cast h
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

/-- **The bound in bits.** If `2^λ' (r − x)² ≤ C·c` (security of the other primitive against the
reduction, of cost at most `C·c`), `x` and `y` are probabilities with `|x − y| ≤ C(T, 2)/2^n`
(the switching lemma) and `T ≤ c`, then `2^λ (r − y)² ≤ c` as soon as `2^(λ+2)·C ≤ 2^λ'` and
`2λ + 3 ≤ n`. -/
theorem bits_core (secBits secBits' n C c T : ℕ) (r x y : ℝ) (hC0 : 0 < C) (hc : 1 ≤ c)
    (hT : T ≤ c) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hX : (2 : ℝ) ^ secBits' * (r - x) ^ 2 ≤ C * c)
    (hs : |x - y| ≤ (T.choose 2 : ℝ) / 2 ^ n)
    (h1 : 2 ^ (secBits + 2) * C ≤ 2 ^ secBits') (h2 : 2 * secBits + 3 ≤ n) :
    (2 : ℝ) ^ secBits * (r - y) ^ 2 ≤ c := by
  set a := r - x with ha
  set s := x - y with hs'
  have hry : r - y = a + s := by rw [ha, hs']; ring
  have hX0 : (0 : ℝ) < 2 ^ secBits := by positivity
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  -- the reduction's part
  have hA : (2 : ℝ) ^ (secBits + 2) * a ^ 2 ≤ c := by
    have h1' : (2 : ℝ) ^ (secBits + 2) * C ≤ 2 ^ secBits' := by exact_mod_cast h1
    have hCR : (0 : ℝ) < C := by exact_mod_cast hC0
    have : (C : ℝ) * ((2 : ℝ) ^ (secBits + 2) * a ^ 2) ≤ C * c := by
      calc (C : ℝ) * ((2 : ℝ) ^ (secBits + 2) * a ^ 2) = (2 ^ (secBits + 2) * C) * a ^ 2 := by
            ring
        _ ≤ 2 ^ secBits' * a ^ 2 := mul_le_mul_of_nonneg_right h1' (sq_nonneg _)
        _ ≤ C * c := hX
    exact le_of_mul_le_mul_left this hCR
  -- the switching part
  have hS : (2 : ℝ) ^ (secBits + 2) * s ^ 2 ≤ c := by
    have hs1 : s ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, hs', abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    by_cases hbig : (2 : ℝ) ^ (secBits + 2) ≤ c
    · calc (2 : ℝ) ^ (secBits + 2) * s ^ 2 ≤ 2 ^ (secBits + 2) * 1 :=
            mul_le_mul_of_nonneg_left hs1 (by positivity)
        _ ≤ c := by rw [mul_one]; exact hbig
    · rw [not_le] at hbig
      have hN0 : (0 : ℝ) < 2 ^ n := by positivity
      have hTc : (T : ℝ) ≤ c := by exact_mod_cast hT
      have hsc : |s| ≤ (c : ℝ) ^ 2 / (2 * 2 ^ n) := by
        calc |s| ≤ (T.choose 2 : ℝ) / 2 ^ n := hs
          _ ≤ ((T : ℝ) ^ 2 / 2) / 2 ^ n := div_le_div_of_nonneg_right (choose_two_le T) hN0.le
          _ ≤ ((c : ℝ) ^ 2 / 2) / 2 ^ n := by gcongr
          _ = (c : ℝ) ^ 2 / (2 * 2 ^ n) := by rw [div_div]
      have hs2 : s ^ 2 ≤ ((c : ℝ) ^ 2 / (2 * 2 ^ n)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsc 2
      -- `2^λ · c³ ≤ 2^(2n)`
      have hpow : (2 : ℝ) ^ (4 * secBits + 6) ≤ 2 ^ (2 * n) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hc3 : (c : ℝ) ^ 3 ≤ (2 ^ (secBits + 2)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hbig.le 3
      have hkey : (2 : ℝ) ^ secBits * (c : ℝ) ^ 3 ≤ (2 ^ n) ^ 2 := by
        calc (2 : ℝ) ^ secBits * (c : ℝ) ^ 3 ≤ 2 ^ secBits * (2 ^ (secBits + 2)) ^ 3 :=
              mul_le_mul_of_nonneg_left hc3 hX0.le
          _ = 2 ^ (4 * secBits + 6) := by rw [← pow_mul, ← pow_add]; ring_nf
          _ ≤ 2 ^ (2 * n) := hpow
          _ = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
      calc (2 : ℝ) ^ (secBits + 2) * s ^ 2
          ≤ 2 ^ (secBits + 2) * ((c : ℝ) ^ 2 / (2 * 2 ^ n)) ^ 2 :=
            mul_le_mul_of_nonneg_left hs2 (by positivity)
        _ = (2 ^ secBits * (c : ℝ) ^ 3) * c / (2 ^ n) ^ 2 := by
            field_simp
            ring
        _ ≤ (2 ^ n) ^ 2 * c / (2 ^ n) ^ 2 := by gcongr
        _ = c := by field_simp
  rw [hry]
  have hsq : (a + s) ^ 2 ≤ 2 * a ^ 2 + 2 * s ^ 2 := by nlinarith [sq_nonneg (a - s)]
  have e : (2 : ℝ) ^ (secBits + 2) = 4 * 2 ^ secBits := by rw [pow_add]; ring
  rw [e] at hA hS
  nlinarith


/-! ### Theorem 4.4 and Corollary 4.5 -/

/-- The cost factor of the reduction from PRF adversaries (on the PRF's parameter word at `λ`) to
block cipher adversaries. -/
noncomputable def redC (secBits keyLen blockLen : ℕ) : ℕ :=
  Relay.relayFactor outSpec (prfPw secBits keyLen blockLen).length blockLen

/-- The cost factor of the reduction from block cipher adversaries (on the block cipher's
parameter word at `λ`) to PRF adversaries. -/
noncomputable def redC' (secBits keyLen blockLen : ℕ) : ℕ :=
  Relay.relayFactor outSpec (bcPw secBits keyLen blockLen).length blockLen

theorem relayFactor_pos (wl La : ℕ) : 0 < Relay.relayFactor outSpec wl La := by
  unfold Relay.relayFactor; omega

theorem time_le_cost (A : Machine 1) : A.time ≤ A.cost := by
  unfold Machine.cost; omega

/-- **Theorem 4.4 (PRF switching lemma).** For a block cipher `E` over `({0,1}^κ, {0,1}^n)` and an
adversary `A` run on any word `w` against `f = E(k, ·)`, `f ←R Perms[X]` and `f ←R Funs[X, X]`:
`| |p₀ − p_perm| − |p₀ − p_fun| | ≤ |p_perm − p_fun| ≤ C(T, 2)/2^n ≤ T²/2N` with `T = A.time`. -/
theorem switching_lemma (p : BlockCipher.Params) (impl : Impl BlockCipher.sig) (A : Machine 1)
    (w : List Bool) :
    |(|outputsOne (game p.blockLen (BlockCipher.realPerm p impl) A w) -
          outputsOne (game p.blockLen (permLaw p.blockLen) A w)| -
        |outputsOne (game p.blockLen (BlockCipher.realPerm p impl) A w) -
          outputsOne (game p.blockLen (funLaw p.blockLen) A w)|)| ≤
      (A.time.choose 2 : ℝ) / 2 ^ p.blockLen := by
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  have := switching p.blockLen A w
  rw [abs_sub_comm] at this
  calc _ = |outputsOne (game p.blockLen (funLaw p.blockLen) A w) -
          outputsOne (game p.blockLen (permLaw p.blockLen) A w)| := by
        congr 1; ring
    _ ≤ _ := this

/-- **Corollary 4.5, "secure block cipher ⇒ secure PRF".** If `E` is a correct block cipher secure
with `λ'` bits, every PRF `F` with the laws of `E` (`F(k, x) = E(k, x)` on keys and blocks) is
secure with `λ` bits as soon as `2^(λ+2) · redC ≤ 2^λ'` and `2λ + 3 ≤ n`. -/
theorem prf_secure_of_blockCipher (secBits secBits' keyLen blockLen : ℕ)
    (impl : Impl BlockCipher.sig)
    (hC : BlockCipher.Correct (bcParams secBits' keyLen blockLen) impl)
    (hS : BlockCipher.Secure (bcParams secBits' keyLen blockLen) impl) (f : Impl PRF.sig)
    (hf : ∀ k x, k.length = keyLen → x.length = blockLen →
      PRF.eval (prfParams secBits keyLen blockLen) f k x =
        BlockCipher.enc (bcParams secBits' keyLen blockLen) impl k x)
    (h1 : 2 ^ (secBits + 2) * redC secBits keyLen blockLen ≤ 2 ^ secBits')
    (h2 : 2 * secBits + 3 ≤ blockLen) :
    PRF.Secure (prfParams secBits keyLen blockLen) f := by
  intro A
  set pB := bcParams secBits' keyLen blockLen
  set pF := prfParams secBits keyLen blockLen
  set w := prfPw secBits keyLen blockLen
  set B := red A w blockLen
  have hB := hS B
  have hcost : B.cost ≤ redC secBits keyLen blockLen * A.cost := Relay.cost_relay_le outSpec A w blockLen
  have e0 : outputsOne (BlockCipher.bcExp pB (BlockCipher.realPerm pB impl) B) =
      outputsOne (PRF.prfExp pF (PRF.realFun pF f) A) := by
    rw [show PRF.prfExp pF (PRF.realFun pF f) A = game blockLen (PRF.realFun pF f) A w from rfl,
      game_real_congr blockLen pB pF impl f rfl rfl hf A w]
    exact outputsOne_game_red blockLen _ (shortFun_real pB impl hC) A w _
  have e1 : outputsOne (BlockCipher.bcExp pB (BlockCipher.idealPerm pB) B) =
      outputsOne (game blockLen (permLaw blockLen) A w) :=
    outputsOne_game_red blockLen _ (shortFun_perm blockLen) A w _
  have e2 : PRF.prfExp pF (PRF.idealFun pF) A = game blockLen (funLaw blockLen) A w := rfl
  unfold IndistBits at hB ⊢
  rw [e0, e1] at hB
  rw [e2]
  refine bits_core secBits secBits' blockLen (redC secBits keyLen blockLen) A.cost A.time _ _ _
    (relayFactor_pos _ _) A.one_le_cost (time_le_cost A) (outputsOne_mem _) (outputsOne_mem _)
    (hB.trans (by exact_mod_cast hcost)) (switching blockLen A w) h1 h2

/-- **Corollary 4.5, "secure PRF ⇒ secure block cipher".** If a correct block cipher `E` has a PRF
`F` with its laws that is secure with `λ'` bits, `E` is secure with `λ` bits as soon as
`2^(λ+2) · redC' ≤ 2^λ'` and `2λ + 3 ≤ n`. -/
theorem blockCipher_secure_of_prf (secBits secBits' keyLen blockLen : ℕ)
    (impl : Impl BlockCipher.sig)
    (hC : BlockCipher.Correct (bcParams secBits keyLen blockLen) impl) (f : Impl PRF.sig)
    (hf : ∀ k x, k.length = keyLen → x.length = blockLen →
      PRF.eval (prfParams secBits' keyLen blockLen) f k x =
        BlockCipher.enc (bcParams secBits keyLen blockLen) impl k x)
    (hS : PRF.Secure (prfParams secBits' keyLen blockLen) f)
    (h1 : 2 ^ (secBits + 2) * redC' secBits keyLen blockLen ≤ 2 ^ secBits')
    (h2 : 2 * secBits + 3 ≤ blockLen) :
    BlockCipher.Secure (bcParams secBits keyLen blockLen) impl := by
  intro A
  set pB := bcParams secBits keyLen blockLen
  set pF := prfParams secBits' keyLen blockLen
  set w := bcPw secBits keyLen blockLen
  set B := red A w blockLen
  have hB := hS B
  have hcost : B.cost ≤ redC' secBits keyLen blockLen * A.cost :=
    Relay.cost_relay_le outSpec A w blockLen
  have e0 : outputsOne (PRF.prfExp pF (PRF.realFun pF f) B) =
      outputsOne (BlockCipher.bcExp pB (BlockCipher.realPerm pB impl) A) := by
    rw [show PRF.prfExp pF (PRF.realFun pF f) B = game blockLen (PRF.realFun pF f) B _ from rfl,
      game_real_congr blockLen pB pF impl f rfl rfl hf B _]
    exact outputsOne_game_red blockLen _ (shortFun_real pB impl hC) A w _
  have e1 : outputsOne (PRF.prfExp pF (PRF.idealFun pF) B) =
      outputsOne (game blockLen (funLaw blockLen) A w) :=
    outputsOne_game_red blockLen _ (shortFun_fun blockLen) A w _
  have e2 : BlockCipher.bcExp pB (BlockCipher.idealPerm pB) A =
      game blockLen (permLaw blockLen) A w := rfl
  unfold IndistBits at hB ⊢
  rw [e0, e1] at hB
  rw [e2]
  have hsw := switching blockLen A w
  rw [abs_sub_comm] at hsw
  refine bits_core secBits secBits' blockLen (redC' secBits keyLen blockLen) A.cost A.time _ _ _
    (relayFactor_pos _ _) A.one_le_cost (time_le_cost A) (outputsOne_mem _) (outputsOne_mem _)
    (hB.trans (by exact_mod_cast hcost)) hsw h1 h2

/-- **Corollary 4.5 with the machines of `F`.** For every correct block cipher implementation, the
PRF `prfImpl` (the preparation of the parameters, then the machine of `E`) has the laws of `E`,
costs at most `prfC` times as much, is well formed, and is secure with `λ` bits when `E` is secure
with `λ'` bits, `2^(λ+2) · redC ≤ 2^λ'` and `2λ + 3 ≤ n`. -/
theorem blockCipher_prf (secBits secBits' keyLen blockLen : ℕ) (impl : Impl BlockCipher.sig)
    (hC : BlockCipher.Correct (bcParams secBits' keyLen blockLen) impl) :
    (∀ k x, k.length = keyLen → x.length = blockLen →
      PRF.eval (prfParams secBits keyLen blockLen) (prfImpl secBits' secBits keyLen blockLen impl)
        k x = BlockCipher.enc (bcParams secBits' keyLen blockLen) impl k x) ∧
    PRF.cost (prfImpl secBits' secBits keyLen blockLen impl) ≤
      prfC secBits' secBits keyLen blockLen * BlockCipher.cost impl ∧
    PRF.WellFormed (prfParams secBits keyLen blockLen)
      (prfImpl secBits' secBits keyLen blockLen impl) ∧
    (BlockCipher.Secure (bcParams secBits' keyLen blockLen) impl →
      2 ^ (secBits + 2) * redC secBits keyLen blockLen ≤ 2 ^ secBits' →
      2 * secBits + 3 ≤ blockLen →
      PRF.Secure (prfParams secBits keyLen blockLen)
        (prfImpl secBits' secBits keyLen blockLen impl)) :=
  ⟨fun k x hk hx => eval_prfImpl secBits' secBits keyLen blockLen impl k x hk hx,
    cost_prfImpl_le secBits' secBits keyLen blockLen impl,
    wellFormed_prfImpl secBits' secBits keyLen blockLen impl hC,
    fun hS h1 h2 => prf_secure_of_blockCipher secBits secBits' keyLen blockLen impl hC hS _
      (fun k x hk hx => eval_prfImpl secBits' secBits keyLen blockLen impl k x hk hx) h1 h2⟩

end Foundations.PRPSwitch
