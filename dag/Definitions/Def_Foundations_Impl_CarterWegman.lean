import Definitions.Def_Foundations_Impl_PRFMAC
import Definitions.Def_Foundations_UHF
import SigabaNeoStd.Lattices.Algo.Words
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds

/-!
# The Carter–Wegman MAC: Theorem 7.9

Boneh–Shoup (v0.6), Section 7.4 (pp. 266–273): for a keyed hash function `H` over
`(K_H, M, Z_N)` and a PRF `F` over `(K_F, R, Z_N)`, the Carter–Wegman MAC `I_CW` over
`(K_H × K_F, M, R × Z_N)` is

  `S((k₁, k₂), m) := r ←R R, v ← H(k₁, m) + F(k₂, r) ∈ Z_N, output (r, v)`,
  `V((k₁, k₂), m, (r, v)) := accept iff v = H(k₁, m) + F(k₂, r)`.

Theorem 7.9 (p. 270): if `F` is a secure PRF, `|R|` is super-poly and `H` is a (computational)
DUF, `I_CW` is a secure MAC; for every MAC adversary `A` making at most `Q` signing queries there
are a PRF adversary `B_F` and a DUF adversary `B_H`, elementary wrappers around `A`, with

  `MACadv[A, I_CW] ≤ PRFadv[B_F, F] + DUFadv[B_H, H] + Q²/(2|R|) + 1/|T|`. (7.24)

This file proves the theorem for the primitives `Foundations.MAC` (`Def_Foundations_MAC`),
`Foundations.PRF` (`Def_Foundations_PRF`) and `Foundations.EpsDUF` (`Def_Foundations_UHF`), for
**any** MAC implementation whose algorithms have the laws of `I_CW` (`IsCWImpl`) and **any** PRF
adversary with the law of the book's `B_F` (`ReductionLaw`).

**Spaces.** The PRF is over `({0,1}^κ_F, {0,1}^n, {0,1}^m)`, so `R = {0,1}^n` and the digest
space is `Z_N` with `N = 2^m`: an `m`-bit word `w` (least significant bit first) is the residue
`dec m w` of its value, and every residue has exactly one `m`-bit word (`toBits m`). The hash is an
`ε`-DUF over `Z_{2^m}` (`dufParams`: keys of `κ_H` bits, the MAC's messages, modulus `2^m`). The
MAC's keys are `k₁ ++ k₂` with `|k₁| = κ_H`, `|k₂| = κ_F`. A tag is the word `r ++ v` with
`|r| = n`, `|v| = m`; `V` rejects every word of another length, so the tag of a pair `(r, v)` is
unique and "`(m, t)` not signed" is the book's "`(m, (r, v))` not signed".

**Main results.**

* `runWith_weight`: **reweighting oracle runs.** If two oracles satisfy
  `O q s y · w(s) = w(y.2) · O' q s y` for a weight `w` of the states, every run satisfies
  `run_O(P, s)(x) · w(s) = w(x.2) · run_{O'}(P, s)(x)`.
* `sum_fix`, `sum_weight`, `sum_weight_fresh`: **counting functions with prescribed values** at
  distinct points: `Σ_f Π_i [f(d_i) = c_i] · 2^m = |Funs|`.
* `bad_le`: **the collision bound.** Against the challenger of Game 2 (tags `r ++ v` uniform), a
  program making at most `b` signing queries repeats a randomizer with probability at most
  `C(b, 2)/2^n`; the clock bounds the queries (`query_bounds_runOracle`), so `b = A.time`.
* `ideal_le` (**Games 1–2**): against `f ←R Funs[{0,1}^n, {0,1}^m]`, every adversary wins with
  probability at most `C(T, 2)/2^n + ε + 2^{-m}`, `T = A.time`. The run against `f` is the run of
  Game 2 reweighted by `w_f(s) = Π_{(m_i, t_i) ∈ s} [t_i consistent with f] · 2^m`
  (`step_weight`, `runWith_weight`), and averaging `w_f` over `f` gives `1` on runs without a
  repeated randomizer (`sum_weight`). On such runs a winning forgery `(m, r ++ v)` either reuses
  the randomizer `r_j` of a signed pair, and then `m ≠ m_j` and
  `H(k₁, m) − H(k₁, m_j) = v − v_j` (`dufEvent`: the DUF adversary's triple
  `(m_j, m, v − v_j)`, a function of Game 2's transcript, which does not depend on `k₁`, so the
  `ε`-DUF bound applies), or it guesses `f` at a fresh point (`sum_weight_fresh`, `2^{-m}`).
* `forgeExp_eq_real` (**Game 0**), `macAdv_le`: **the bound (7.24)**,
  `MACadv[A, I_CW] ≤ PRFadv[B, F] + C(T, 2)/2^n + ε + 2^{-m}`.
* `secure_of_reduction`: **Theorem 7.9 in bits.** If `F` is well formed, deterministic and secure
  with `λ'` bits, `H` is a deterministic `ε`-DUF, and every adversary has a PRF adversary with the
  reduction law and `cost B ≤ C · cost A`, then `I_CW` is secure with `λ` bits as soon as
  `2^(2λ + 4) · C ≤ 2^λ'`, `2^(λ + 2) · ε ≤ 1`, `λ + 2 ≤ m` and `2λ + 1 ≤ n`: the bits are
  `min(⌊(λ' − log₂ C)/2⌋ − 2, log₂(1/ε) − 2, m − 2, ⌊(n − 1)/2⌋)`. The last term is the birthday
  bound on randomizers in the linear measure of `WinBits` (an adversary of cost `c < 2^λ` makes
  at most `c` queries, `2^λ · c²/2^(n+1) ≤ c/4` iff `2^(λ + 1) c ≤ 2^(n − 1)`; for `c ≥ 2^λ` there is
  nothing to prove).
* `correct_of_isCWImpl`: an implementation with the laws of `I_CW` for deterministic `H` and `F`
  is correct.

**Modelling choices.**

* The book's `H` is a computational DUF and `B_H` an explicit adversary; here `H` is an `ε`-DUF
  (Definition 7.5, statistical, as the DAG's `EpsDUF` primitive), so `DUFadv[B_H, H] ≤ ε` for the
  book's `B_H` whatever its cost, and no machine for `B_H` is needed.
* `T = Z_N` with `N = 2^m` = the PRF's output space `{0,1}^m` (the book requires both to be
  `T`). A hash with digests in another `Z_N` (e.g. `H_xpoly` modulo a Mersenne prime) is used
  through its digest words read in `Z_{2^m}`, with its own `ε` over `Z_{2^m}`
  (`Def_Foundations_Impl_CarterWegmanPoly`).
* The book's `Q` is the adversary's clock `A.time` (its queries are bounded by its steps), and
  `Q²/(2|R|)` is `C(T, 2)/2^n`.
* `ReductionLaw` is the law of the book's `B_F` against every deterministic function
  `g : {0,1}^n → {0,1}^m`: it draws `k₁`, answers `A`'s signing queries with
  `r ←R {0,1}^n, v = H(k₁, m) + g(r)` (querying `g` at `r`), and outputs `1` iff `A`'s forgery wins
  against the MAC of `g` (one more query of `g`).
-/

namespace Foundations

open SigabaNeo Cslib
open scoped ENNReal

namespace CarterWegman

open PRFMAC (ind ind_pos ind_neg ind_le_one ind_mono)

/-! ### Reweighting oracle runs -/

section Weight

variable {Q σ α : Type}

/-- **Reweighting oracle runs.** If `O q s y · w(s) = w(y.2) · O' q s y` for all queries, states
and outcomes, every run of a program satisfies the same identity. -/
theorem runWith_weight (O O' : Q → StateT σ PMF (List Bool)) (w : σ → ℝ≥0∞)
    (h : ∀ q s y, O q s y * w s = w y.2 * O' q s y)
    (P : ProbOracleComp (fun _ : Q => List Bool) α) :
    ∀ s x, ProbOracleComp.runWith O P s x * w s = w x.2 * ProbOracleComp.runWith O' P s x := by
  induction P using ProbOracleComp.induction with
  | pure a =>
    intro s x
    rw [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure, PMF.pure_apply]
    by_cases hx : x = (a, s)
    · subst hx; simp [mul_comm]
    · simp [hx]
  | sample_bind n cont ih =>
    intro s x
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.bind_apply,
      PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [mul_assoc, ih i s x]
    ring
  | query_bind q cont ih =>
    intro s x
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_apply]
    rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    calc O q s y * ProbOracleComp.runWith O (cont y.1) y.2 x * w s
        = (O q s y * w s) * ProbOracleComp.runWith O (cont y.1) y.2 x := by ring
      _ = O' q s y * (ProbOracleComp.runWith O (cont y.1) y.2 x * w y.2) := by rw [h]; ring
      _ = O' q s y * (w x.2 * ProbOracleComp.runWith O' (cont y.1) y.2 x) := by rw [ih]
      _ = w x.2 * (O' q s y * ProbOracleComp.runWith O' (cont y.1) y.2 x) := by ring

end Weight

/-! ### Counting functions with prescribed values -/

section Count

variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R]

/-- Prescribing the value at a point `d` that `P` does not read divides the sum by `|R|`. -/
theorem sum_fix (d : D) (c : R) (P : (D → R) → ℝ≥0∞)
    (hP : ∀ f z, P (Function.update f d z) = P f) :
    (Fintype.card R : ℝ≥0∞) * ∑ f : D → R, ind (f d = c) * P f = ∑ f : D → R, P f := by
  rw [← PRFMAC.sum_update d (fun f => ind (f d = c) * P f)]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Function.update_self, hP]
  rw [Finset.sum_eq_single c]
  · rw [ind_pos rfl, one_mul]
  · intro z _ hz; rw [ind_neg hz, zero_mul]
  · intro h; exact absurd (Finset.mem_univ c) h

end Count

/-! ### Words of `Z_{2^m}` -/

section Words

open SigabaNeo.Lattices.Algo

/-- `UHF.wordVal` is the library's `val` (least significant bit first). -/
theorem wordVal_eq_val : ∀ w : List Bool, UHF.wordVal w = val w
  | [] => rfl
  | b :: w => by
    simp only [UHF.wordVal, List.foldr_cons, val_cons] at *
    rw [show List.foldr (fun b n => 2 * n + b.toNat) 0 w = UHF.wordVal w from rfl,
      wordVal_eq_val w]
    ring

/-- The digest of a word in `Z_{2^m}` is its residue `dec m`. -/
theorem digest_eq_dec (m : ℕ) (w : List Bool) : UHF.digest (2 ^ m) w = dec m w := by
  rw [UHF.digest, dec, wordVal_eq_val]

/-- **The tag value** `v = H + F` in `Z_{2^m}`, as its `m`-bit word. -/
def addTag (m : ℕ) (h y : List Bool) : List Bool := toBits m (UHF.wordVal h + UHF.wordVal y)

theorem length_addTag (m : ℕ) (h y : List Bool) : (addTag m h y).length = m := length_toBits _ _

theorem dec_addTag (m : ℕ) (h y : List Bool) : dec m (addTag m h y) = dec m h + dec m y := by
  rw [addTag, dec_toBits, wordVal_eq_val, wordVal_eq_val, Nat.cast_add]
  rfl

/-- The `m`-bit word of a residue. -/
def wordOf (m : ℕ) (z : ZMod (2 ^ m)) : List Bool := toBits m z.val

theorem dec_wordOf (m : ℕ) (z : ZMod (2 ^ m)) : dec m (wordOf m z) = z := by
  rw [wordOf, ← zmodEnc_enc, dec_enc]

theorem wordOf_dec {m : ℕ} {w : List Bool} (hw : w.length = m) : wordOf m (dec m w) = w := by
  rw [wordOf, ← zmodEnc_enc, enc_dec hw]

theorem length_wordOf (m : ℕ) (z : ZMod (2 ^ m)) : (wordOf m z).length = m := length_toBits _ _

/-- `m`-bit words with the same residue are equal. -/
theorem eq_of_dec_eq {m : ℕ} {v w : List Bool} (hv : v.length = m) (hw : w.length = m)
    (h : dec m v = dec m w) : v = w := by
  rw [← wordOf_dec hv, ← wordOf_dec hw, h]

/-- **Solving the tag equation**: on `m`-bit words, `H + y = v` iff `y` is the word of `v − H`. -/
theorem addTag_eq_iff {m : ℕ} {h y v : List Bool} (hy : y.length = m) (hv : v.length = m) :
    addTag m h y = v ↔ y = wordOf m (dec m v - dec m h) := by
  constructor
  · intro he
    have := congrArg (dec m) he
    rw [dec_addTag] at this
    rw [← wordOf_dec hy]
    congr 1
    rw [← this]; ring
  · intro he
    refine eq_of_dec_eq (length_addTag _ _ _) hv ?_
    rw [dec_addTag, he, dec_wordOf]; ring

end Words

end CarterWegman

end Foundations
