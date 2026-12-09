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

/-! ### The Carter–Wegman MAC -/

/-- The parameters of the `ε`-DUF of `I_CW`: keys of `κ_H` bits, the MAC's messages, digests in
`Z_{2^m}` (`m` the PRF's output length). -/
def dufParams (pM : MAC.Params) (pF : PRF.Params) (hashKeyLen : ℕ) (eps : ℚ) : UHF.DUFParams :=
  { keyLen := hashKeyLen, msgLens := pM.msgLens, modulus := 2 ^ pF.outLen, eps := eps }

/-- `S` with the hash law `hk = H(k₁, ·)` and the function law `g = F(k₂, ·)`:
`r ←R {0,1}^n`, output `r ++ (H(k₁, m) + g(r))`. -/
noncomputable def signWith (n m : ℕ) (hk g : List Bool → PMF (List Bool)) (x : List Bool) :
    PMF (List Bool) :=
  (uniformWord n).bind fun r => (hk x).bind fun h => (g r).map fun y => r ++ addTag m h y

/-- The acceptance decision of `V` with the hash law `hk` and the function law `g`: a tag of
`n + m` bits `r ++ v` is accepted iff `v = H(k₁, m) + g(r)`; every other word is rejected. -/
noncomputable def accWith (n m : ℕ) (hk g : List Bool → PMF (List Bool)) (x t : List Bool) :
    PMF Bool :=
  if t.length = n + m then
    (hk x).bind fun h => (g (t.take n)).map fun y => decide (addTag m h y = t.drop n)
  else PMF.pure false

/-- `H(k₁, ·)` with the DUF's parameter word. -/
noncomputable def hashK (pH : UHF.DUFParams) (hImpl : Impl UHF.sig) (k₁ : List Bool) :
    List Bool → PMF (List Bool) :=
  UHF.hash hImpl (UHF.dufParamsWord pH) k₁

/-- **The laws of `I_CW`.** On every key `k = k₁ ++ k₂` (`|k₁| = κ_H`) and every message `m`,
`S(k, m)` is `r ←R {0,1}^n, r ++ (H(k₁, m) + F(k₂, r))`, and the acceptance decision of `V(k, m, t)`
is that of `t = r ++ v`, `|r| = n`, `|v| = m`, `v = H(k₁, m) + F(k₂, r)`. -/
def IsCWImpl (pM : MAC.Params) (pH : UHF.DUFParams) (pF : PRF.Params) (hImpl : Impl UHF.sig)
    (fImpl : Impl PRF.sig) (impl : Impl MAC.sig) : Prop :=
  ∀ k : List Bool, k.length = pM.keyLen → ∀ x, MAC.IsMsg pM x →
    MAC.sign pM impl k x = signWith pF.inLen pF.outLen (hashK pH hImpl (k.take pH.keyLen))
        (PRF.eval pF fImpl (k.drop pH.keyLen)) x ∧
      ∀ t, MAC.accepts pM impl k x t = accWith pF.inLen pF.outLen
        (hashK pH hImpl (k.take pH.keyLen)) (PRF.eval pF fImpl (k.drop pH.keyLen)) x t

/-- Attack Game 6.1 against the Carter–Wegman MAC of the function law `g` (in place of
`F(k₂, ·)`), with `k₁ ←R {0,1}^κ_H`. -/
noncomputable def gameWith (pM : MAC.Params) (pH : UHF.DUFParams) (n m : ℕ)
    (hImpl : Impl UHF.sig) (g : List Bool → PMF (List Bool)) (A : Machine 1) : PMF Bool :=
  (uniformWord pH.keyLen).bind fun k₁ =>
    PRFMAC.forgeWith pM (signWith n m (hashK pH hImpl k₁) g) (accWith n m (hashK pH hImpl k₁) g) A

/-- **Game 0**: Attack Game 6.1 against an implementation with the laws of `I_CW` is the game
against the MAC of `g = F(k₂, ·)`, `k₂ ←R {0,1}^κ_F`. -/
theorem forgeExp_eq_real (pM : MAC.Params) (pH : UHF.DUFParams) (pF : PRF.Params)
    (hImpl : Impl UHF.sig) (fImpl : Impl PRF.sig) (impl : Impl MAC.sig)
    (h : IsCWImpl pM pH pF hImpl fImpl impl) (hkey : pM.keyLen = pH.keyLen + pF.keyLen)
    (A : Machine 1) :
    MAC.forgeExp pM impl A =
      (PRF.realFun pF fImpl).bind fun g => gameWith pM pH pF.inLen pF.outLen hImpl g A := by
  calc MAC.forgeExp pM impl A
      = (uniformWord pH.keyLen).bind fun a => (uniformWord pF.keyLen).bind fun b =>
          PRFMAC.forgeWith pM (signWith pF.inLen pF.outLen (hashK pH hImpl a) (PRF.eval pF fImpl b))
            (accWith pF.inLen pF.outLen (hashK pH hImpl a) (PRF.eval pF fImpl b)) A := by
        rw [PRFMAC.forgeExp_eq_forgeWith, hkey]
        show (BitString.uniformList (pH.keyLen + pF.keyLen)).bind _ = _
        rw [BitString.uniformList_add, PMF.bind_bind]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a ha => ?_
        rw [PMF.bind_map]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b hb => ?_
        have ha' := BitString.length_of_mem_support_uniformList ha
        have hb' := BitString.length_of_mem_support_uniformList hb
        have hk : (a ++ b).length = pM.keyLen := by rw [List.length_append, ha', hb', hkey]
        have ht : (a ++ b).take pH.keyLen = a := List.take_left' ha'
        have hd : (a ++ b).drop pH.keyLen = b := List.drop_left' ha'
        exact PRFMAC.forgeWith_congr pM (fun x hx => by rw [(h _ hk x hx).1, ht, hd])
          (fun x t hx => by rw [(h _ hk x hx).2 t, ht, hd]) A
    _ = _ := by
        rw [PMF.bind_comm, PRF.realFun, PMF.bind_map]
        rfl

/-! ### The reduction -/

/-- **The law of the PRF adversary** `B` of `A` (the book's `B_F`): against the PRF challenger
answering with any deterministic function `g : {0,1}^n → {0,1}^m`, `B` outputs `[true]` with the
probability that `A` wins Attack Game 6.1 against the Carter–Wegman MAC of `g`. (`B` draws `k₁`,
answers each signing query `m` with `r ←R {0,1}^n` and `r ++ (H(k₁, m) + g(r))`, querying `g` at
`r`, and checks `A`'s forgery `(m, r ++ v)` by querying `g` at `r`.) -/
def ReductionLaw (pM : MAC.Params) (pH : UHF.DUFParams) (pF : PRF.Params) (hImpl : Impl UHF.sig)
    (A B : Machine 1) : Prop :=
  ∀ g, PRFMAC.DetFun pF.inLen pF.outLen g →
    (B.runWith (PRF.evalOracle pF.inLen g) (PRF.paramsWord pF) ()).toOuterMeasure
        {x | x.1 = [true]} =
      (gameWith pM pH pF.inLen pF.outLen hImpl g A).toOuterMeasure {b | b = true}

/-- A PRF adversary with the reduction law outputs `1` in the PRF experiment with `f ← fLaw` with
the probability that `A` wins against the MAC of `f`. -/
theorem outputsOne_prfExp (pM : MAC.Params) (pH : UHF.DUFParams) (pF : PRF.Params)
    (hImpl : Impl UHF.sig) (A B : Machine 1) (hB : ReductionLaw pM pH pF hImpl A B)
    (fLaw : PMF (List Bool → PMF (List Bool)))
    (hf : ∀ g ∈ fLaw.support, PRFMAC.DetFun pF.inLen pF.outLen g) :
    outputsOne (PRF.prfExp pF fLaw B) =
      prob (fLaw.bind fun g => gameWith pM pH pF.inLen pF.outLen hImpl g A) (· = true) := by
  unfold outputsOne prob PRF.prfExp
  congr 1
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun g => ?_
  by_cases hg : g ∈ fLaw.support
  · rw [hB g (hf g hg)]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hg, zero_mul, zero_mul]

/-! ### Uniform words -/

theorem uniformWord_apply {n : ℕ} {w : List Bool} (hw : w.length = n) :
    uniformWord n w = (2 ^ n)⁻¹ := by
  have h := BitString.uniformList_map_apply id n w
  simp only [PMF.map_id, id_eq] at h
  show BitString.uniformList n w = _
  rw [h]
  have hc : (Finset.univ.filter fun r : Fin n → Bool => List.ofFn r = w) = {PRF.wordFun n w} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro rfl; exact (PRF.wordFun_funWord r).symm
    · rintro rfl; subst hw; exact PRF.funWord_wordFun w
  rw [hc]
  simp

theorem uniformWord_apply_of_ne {n : ℕ} {w : List Bool} (hw : w.length ≠ n) :
    uniformWord n w = 0 :=
  (PMF.apply_eq_zero_iff _ _).mpr fun h => hw (BitString.length_of_mem_support_uniformList h)

theorem uniformWord_apply_ind (n : ℕ) (w : List Bool) :
    uniformWord n w = ind (w.length = n) * (2 ^ n)⁻¹ := by
  by_cases hw : w.length = n
  · rw [uniformWord_apply hw, ind_pos hw, one_mul]
  · rw [uniformWord_apply_of_ne hw, ind_neg hw, zero_mul]

/-- `2^m / 2^(n + m) = 1 / 2^n` in `ℝ≥0∞`. -/
theorem two_pow_mul_inv (n m : ℕ) :
    (2 : ℝ≥0∞) ^ m * ((2 : ℝ≥0∞) ^ (n + m))⁻¹ = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have h0 : ∀ k : ℕ, (2 : ℝ≥0∞) ^ k ≠ 0 := fun k => pow_ne_zero _ (by norm_num)
  have ht : ∀ k : ℕ, (2 : ℝ≥0∞) ^ k ≠ ⊤ := fun k => ENNReal.pow_ne_top (by norm_num)
  rw [pow_add, ENNReal.mul_inv (Or.inl (h0 n)) (Or.inl (ht n)), mul_comm ((2 : ℝ≥0∞) ^ n)⁻¹,
    ← mul_assoc, ENNReal.mul_inv_cancel (h0 m) (ht m), one_mul]

/-- The sum of `ν y · [P y]` is the probability of `P`. -/
theorem tsum_mul_ind {β : Type} (ν : PMF β) (P : β → Prop) :
    ∑' y, ν y * ind (P y) = ν.toOuterMeasure {y | P y} := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun y => ?_
  by_cases hy : P y
  · rw [ind_pos hy, mul_one, Set.indicator_of_mem (show y ∈ {y | P y} from hy)]
  · rw [ind_neg hy, mul_zero, Set.indicator_of_notMem (show y ∉ {y | P y} from hy)]

theorem tsum_mul_ind_le_one {β : Type} (ν : PMF β) (P : β → Prop) :
    ∑' y, ν y * ind (P y) ≤ 1 := by
  calc ∑' y, ν y * ind (P y) ≤ ∑' y, ν y :=
        ENNReal.tsum_le_tsum fun y => mul_le_of_le_one_right' (ind_le_one _)
    _ = 1 := PMF.tsum_coe ν

/-- The law of a pair `(t, s ++ [(x, t)])`. -/
theorem map_pair_apply (μ : PMF (List Bool)) (x : List Bool) (s : List (List Bool × List Bool))
    (y : List Bool × List (List Bool × List Bool)) :
    (μ.map fun t => (t, s ++ [(x, t)])) y = if y.2 = s ++ [(x, y.1)] then μ y.1 else 0 := by
  rw [PMF.map_apply]
  by_cases hy : y.2 = s ++ [(x, y.1)]
  · rw [if_pos hy, tsum_eq_single y.1]
    · rw [if_pos (show y = (y.1, s ++ [(x, y.1)]) from Prod.ext rfl hy)]
    · intro t ht
      rw [if_neg]
      rintro rfl
      exact ht rfl
  · rw [if_neg hy]
    refine tsum_eq_zero_iff.mpr fun t => if_neg ?_
    rintro rfl
    exact hy rfl

/-! ### Games 1 and 2: the random function and the forgetful challenger -/

section Ideal

variable (pM : MAC.Params) (n m : ℕ) (hf : List Bool → List Bool)

/-- **The challenger of Game 2**: every signing query on a message is answered with a uniform word
of `n + m` bits (`r ←R {0,1}^n`, `v ←R Z_{2^m}`), independently of the keys. -/
noncomputable def oracle2 : Fin 1 × List Bool → StateT (List (List Bool × List Bool)) PMF (List Bool) :=
  PRFMAC.gameOracle pM fun _ => uniformWord (n + m)

/-- The challenger against the random function `F` and the hash function `hf` (Game 1). -/
noncomputable def oracleF (F : PRF.Funs n m) :
    Fin 1 × List Bool → StateT (List (List Bool × List Bool)) PMF (List Bool) :=
  PRFMAC.gameOracle pM (signWith n m (fun x => PMF.pure (hf x)) (PRF.applyFun F))

/-- The signed pair (or forgery) `(m, r ++ v)` is consistent with `F`: `|r| = n`, `|v| = m` and
`v = hf(m) + F(r)`. -/
def Cons (F : PRF.Funs n m) (e : List Bool × List Bool) : Prop :=
  e.2.length = n + m ∧ addTag m (hf e.1) (PRF.funWord (F (PRF.wordFun n (e.2.take n)))) = e.2.drop n

/-- **The weight of a state** against `F`: `Π_i [(m_i, t_i) consistent with F] · 2^m`. -/
noncomputable def weight (F : PRF.Funs n m) (s : List (List Bool × List Bool)) : ℝ≥0∞ :=
  (s.map fun e => ind (Cons n m hf F e) * 2 ^ m).prod

/-- The randomizer of a signed pair, as a point of `{0,1}^n`. -/
def pt (e : List Bool × List Bool) : Fin n → Bool := PRF.wordFun n (e.2.take n)

/-- The value of `F` at the randomizer that a signed pair prescribes: `v − hf(m)`. -/
def needed (e : List Bool × List Bool) : Fin m → Bool :=
  PRF.wordFun m (wordOf m (SigabaNeo.Lattices.Algo.dec m (e.2.drop n) -
    SigabaNeo.Lattices.Algo.dec m (hf e.1)))

/-- No randomizer is repeated. -/
def Good (s : List (List Bool × List Bool)) : Prop := (s.map fun e => e.2.take n).Nodup

/-- The invariant of Game 2's states: signed messages, tags of `n + m` bits. -/
def Inv2 (s : List (List Bool × List Bool)) : Prop :=
  ∀ e ∈ s, MAC.IsMsg pM e.1 ∧ e.2.length = n + m

variable {pM n m hf}

theorem cons_iff {F : PRF.Funs n m} {e : List Bool × List Bool} :
    Cons n m hf F e ↔ e.2.length = n + m ∧ F (pt n e) = needed n m hf e := by
  unfold Cons
  refine and_congr_right fun hl => ?_
  have hd : (e.2.drop n).length = m := by rw [List.length_drop, hl]; omega
  rw [addTag_eq_iff (PRF.funWord_length _) hd]
  constructor
  · intro h
    rw [needed, ← h, PRF.wordFun_funWord]
    rfl
  · intro h
    rw [pt] at h
    rw [h, needed]
    have := PRF.funWord_wordFun (wordOf m (SigabaNeo.Lattices.Algo.dec m (e.2.drop n) -
      SigabaNeo.Lattices.Algo.dec m (hf e.1)))
    rwa [length_wordOf] at this

theorem weight_nil (F : PRF.Funs n m) : weight n m hf F [] = 1 := rfl

theorem weight_append (F : PRF.Funs n m) (s : List (List Bool × List Bool))
    (e : List Bool × List Bool) :
    weight n m hf F (s ++ [e]) = weight n m hf F s * (ind (Cons n m hf F e) * 2 ^ m) := by
  simp [weight, List.map_append, List.prod_append]

theorem weight_cons (F : PRF.Funs n m) (s : List (List Bool × List Bool))
    (e : List Bool × List Bool) :
    weight n m hf F (e :: s) = (ind (Cons n m hf F e) * 2 ^ m) * weight n m hf F s := by
  simp [weight]

theorem cons_of_weight_ne_zero {F : PRF.Funs n m} {s : List (List Bool × List Bool)}
    (h : weight n m hf F s ≠ 0) : ∀ e ∈ s, Cons n m hf F e := by
  intro e he
  by_contra hc
  apply h
  rw [weight, List.prod_eq_zero_iff]
  exact List.mem_map.mpr ⟨e, he, by rw [ind_neg hc, zero_mul]⟩

/-- `S` against `F`: the probability of the tag `t` is `[consistent] / 2^n`. -/
theorem signF_apply (F : PRF.Funs n m) (x t : List Bool) :
    signWith n m (fun x => PMF.pure (hf x)) (PRF.applyFun F) x t =
      ind (Cons n m hf F (x, t)) * (2 ^ n)⁻¹ := by
  have e : signWith n m (fun x => PMF.pure (hf x)) (PRF.applyFun F) x =
      (uniformWord n).bind fun r =>
        PMF.pure (r ++ addTag m (hf x) (PRF.funWord (F (PRF.wordFun n r)))) := by
    simp only [signWith, PRF.applyFun, PMF.pure_bind, PMF.pure_map]
  rw [e, PMF.bind_apply]
  by_cases hc : Cons n m hf F (x, t)
  · rw [ind_pos hc, one_mul, tsum_eq_single (t.take n)]
    · have hl : (t.take n).length = n := by
        rw [List.length_take]; have := hc.1; simp only at this; omega
      rw [uniformWord_apply hl, PMF.pure_apply, if_pos, mul_one]
      have h2 := hc.2
      simp only at h2
      rw [h2, List.take_append_drop]
    · intro r hr
      rw [PMF.pure_apply]
      by_cases hrn : r.length = n
      · rw [if_neg, mul_zero]
        intro ht
        apply hr
        rw [ht, List.take_left' hrn]
      · rw [uniformWord_apply_of_ne hrn, zero_mul]
  · rw [ind_neg hc, zero_mul]
    refine tsum_eq_zero_iff.mpr fun r => ?_
    rw [PMF.pure_apply]
    by_cases hrn : r.length = n
    · rw [if_neg, mul_zero]
      intro ht
      apply hc
      refine ⟨by simp only; rw [ht, List.length_append, hrn, length_addTag], ?_⟩
      simp only
      rw [ht, List.take_left' hrn, List.drop_left' hrn]
    · rw [uniformWord_apply_of_ne hrn, zero_mul]

/-- **One step of the challengers**: Game 1's challenger against `F` is Game 2's reweighted by
`weight F`. -/
theorem step_weight (F : PRF.Funs n m) (q : Fin 1 × List Bool) (s : List (List Bool × List Bool))
    (y : List Bool × List (List Bool × List Bool)) :
    oracleF pM n m hf F q s y * weight n m hf F s = weight n m hf F y.2 * oracle2 pM n m q s y := by
  unfold oracleF oracle2 PRFMAC.gameOracle
  split_ifs with hq
  · rw [map_pair_apply, map_pair_apply]
    split_ifs with hy
    · rw [hy, weight_append, signF_apply, uniformWord_apply_ind]
      by_cases hc : Cons n m hf F (q.2, y.1)
      · rw [ind_pos hc, ind_pos hc.1, ← two_pow_mul_inv n m]
        ring
      · rw [ind_neg hc]
        ring
    · ring
  · rw [PMF.pure_apply]
    split_ifs with hy
    · rw [hy]; ring
    · ring

/-- **Game 1 is Game 2 reweighted**: the run against `F` gives every outcome `x` the probability
`weight F x.2` times its probability in Game 2. -/
theorem runF_eq (F : PRF.Funs n m) (A : Machine 1) (w : List Bool)
    (x : List Bool × List (List Bool × List Bool)) :
    A.runWith (oracleF pM n m hf F) w [] x = weight n m hf F x.2 * A.runWith (oracle2 pM n m) w [] x := by
  have := runWith_weight (oracleF pM n m hf F) (oracle2 pM n m) (weight n m hf F) (step_weight F)
    (A.machine.runOracle A.time w) [] x
  rw [weight_nil, mul_one] at this
  exact this

end Ideal

/-! ### Counting the functions consistent with a transcript -/

section Counting

variable {pM : MAC.Params} {n m : ℕ} {hf : List Bool → List Bool}

theorem card_out (m : ℕ) : (Fintype.card (Fin m → Bool) : ℝ≥0∞) = 2 ^ m := by
  simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem pt_ne_of_take_ne {e e' : List Bool × List Bool} (he : n ≤ e.2.length)
    (he' : n ≤ e'.2.length) (h : e.2.take n ≠ e'.2.take n) : pt n e ≠ pt n e' := by
  intro hp
  apply h
  have l1 : (e.2.take n).length = n := by rw [List.length_take]; omega
  have l2 : (e'.2.take n).length = n := by rw [List.length_take]; omega
  exact PRFMAC.wordFun_inj l1 l2 hp

/-- The weight does not read `F` at a point that is not a randomizer of the state. -/
theorem weight_update (F : PRF.Funs n m) (s : List (List Bool × List Bool)) (d : Fin n → Bool)
    (hd : ∀ e ∈ s, pt n e ≠ d) (z : Fin m → Bool) :
    weight n m hf (Function.update F d z) s = weight n m hf F s := by
  unfold weight
  congr 1
  refine List.map_congr_left fun e he => ?_
  have hc : Cons n m hf (Function.update F d z) e ↔ Cons n m hf F e := by
    unfold Cons
    have : Function.update F d z (PRF.wordFun n (e.2.take n)) = F (PRF.wordFun n (e.2.take n)) :=
      Function.update_of_ne (hd e he) _ _
    rw [this]
  show ind (Cons n m hf (Function.update F d z) e) * 2 ^ m = ind (Cons n m hf F e) * 2 ^ m
  rw [propext hc]

/-- **Averaging the weight**: on a state of Game 2 without repeated randomizers, the weights of
all functions sum to the number of functions. -/
theorem sum_weight : ∀ s : List (List Bool × List Bool), (∀ e ∈ s, e.2.length = n + m) →
    Good n s → ∑ F : PRF.Funs n m, weight n m hf F s = Fintype.card (PRF.Funs n m)
  | [], _, _ => by simp [weight_nil]
  | e :: s, hl, hg => by
    have hl' : ∀ e' ∈ s, e'.2.length = n + m := fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    have hg' : Good n s := (List.nodup_cons.mp hg).2
    have hfresh : ∀ e' ∈ s, pt n e' ≠ pt n e := by
      intro e' he'
      refine pt_ne_of_take_ne (by rw [hl' e' he']; omega) (by rw [hl e (by simp)]; omega) ?_
      intro h
      exact (List.nodup_cons.mp hg).1 (List.mem_map.mpr ⟨e', he', h⟩)
    have hle : e.2.length = n + m := hl e (by simp)
    calc ∑ F : PRF.Funs n m, weight n m hf F (e :: s)
        = (Fintype.card (Fin m → Bool) : ℝ≥0∞) *
            ∑ F : PRF.Funs n m, ind (F (pt n e) = needed n m hf e) * weight n m hf F s := by
          rw [card_out, Finset.mul_sum]
          refine Finset.sum_congr rfl fun F _ => ?_
          rw [weight_cons]
          have : ind (Cons n m hf F e) = ind (F (pt n e) = needed n m hf e) := by
            rw [propext (cons_iff.trans (and_iff_right hle))]
          rw [this]; ring
      _ = ∑ F : PRF.Funs n m, weight n m hf F s :=
          sum_fix (pt n e) (needed n m hf e) (fun F => weight n m hf F s)
            fun F z => weight_update F s _ hfresh z
      _ = _ := sum_weight s hl' hg'

/-- **A fresh point**: prescribing in addition the value at a point that is no randomizer of the
state divides the sum by `2^m`. -/
theorem sum_weight_fresh (s : List (List Bool × List Bool)) (hl : ∀ e ∈ s, e.2.length = n + m)
    (hg : Good n s) (d : Fin n → Bool) (hd : ∀ e ∈ s, pt n e ≠ d) (c : Fin m → Bool) :
    (2 : ℝ≥0∞) ^ m * ∑ F : PRF.Funs n m, weight n m hf F s * ind (F d = c) =
      Fintype.card (PRF.Funs n m) := by
  rw [← sum_weight s hl hg, ← card_out m,
    ← sum_fix d c (fun F => weight n m hf F s) fun F z => weight_update F s d hd z]
  congr 1
  exact Finset.sum_congr rfl fun F _ => mul_comm _ _

end Counting

/-! ### The collision bound -/

section Collision

variable {pM : MAC.Params} {n m : ℕ}

theorem good_append {s : List (List Bool × List Bool)} {e : List Bool × List Bool} :
    Good n (s ++ [e]) ↔ Good n s ∧ e.2.take n ∉ s.map fun e => e.2.take n := by
  unfold Good
  rw [List.map_append, List.nodup_append_comm, List.map_singleton, List.singleton_append,
    List.nodup_cons]
  exact and_comm

/-- One step of Game 2's challenger repeats a randomizer with probability at most `|s|/2^n`. -/
theorem step_bad_le (q : Fin 1 × List Bool) (s : List (List Bool × List Bool)) (hs : Good n s) :
    ∑' y, oracle2 pM n m q s y * ind (¬ Good n y.2) ≤ (s.length : ℝ≥0∞) * (2 ^ n)⁻¹ := by
  rw [tsum_mul_ind]
  unfold oracle2 PRFMAC.gameOracle
  split_ifs with hq
  · rw [PMF.toOuterMeasure_map_apply]
    calc (uniformWord (n + m)).toOuterMeasure
          ((fun t => (t, s ++ [(q.2, t)])) ⁻¹' {y | ¬ Good n y.2})
        ≤ (uniformWord (n + m)).toOuterMeasure
          (List.take n ⁻¹' ((s.map fun e => e.2.take n).toFinset : Set (List Bool))) := by
          refine (uniformWord (n + m)).toOuterMeasure.mono fun t ht => ?_
          simp only [Set.mem_preimage, Set.mem_setOf_eq] at ht
          simp only [Set.mem_preimage, Finset.mem_coe, List.mem_toFinset]
          by_contra hn
          exact ht (good_append.mpr ⟨hs, hn⟩)
      _ = (uniformWord n).toOuterMeasure ((s.map fun e => e.2.take n).toFinset : Set (List Bool)) := by
          rw [← PMF.toOuterMeasure_map_apply]
          show (PMF.map (List.take n) (BitString.uniformList (n + m))).toOuterMeasure _ = _
          rw [BitString.uniformList_take (n := n + m) (k := n) (by omega)]
      _ ≤ ((s.map fun e => e.2.take n).toFinset.card : ℝ≥0∞) * (1 / 2 ^ n) :=
          BitString.toOuterMeasure_uniformList_finset_le n _
      _ ≤ (s.length : ℝ≥0∞) * (2 ^ n)⁻¹ := by
          rw [one_div]
          gcongr
          exact_mod_cast (List.toFinset_card_le _).trans (by simp)
  · rw [PMF.toOuterMeasure_pure_apply, if_neg (show ([], s) ∉ {y : List Bool × _ | ¬ Good n y.2}
      from fun h => h hs)]
    exact zero_le

theorem oracle2_support (q : Fin 1 × List Bool) (s : List (List Bool × List Bool))
    (y : List Bool × List (List Bool × List Bool)) (hy : y ∈ (oracle2 pM n m q s).support) :
    y.2 = s ∨ ∃ t, t.length = n + m ∧ MAC.IsMsg pM q.2 ∧ y.2 = s ++ [(q.2, t)] := by
  unfold oracle2 PRFMAC.gameOracle at hy
  split_ifs at hy with hq
  · obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact Or.inr ⟨t, BitString.length_of_mem_support_uniformList ht, hq, rfl⟩
  · rw [PMF.mem_support_pure_iff] at hy
    subst hy
    exact Or.inl rfl

/-- **The collision bound**: against Game 2's challenger, a program making at most `b` signing
queries, started in a state of `|s|` pairs without repeated randomizers, ends with a repeated
randomizer with probability at most `(b |s| + C(b, 2))/2^n`. -/
theorem bad_le {α : Type} (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) (b : ℕ)
    (hP : P.IsQueryBounded b) : ∀ s, Good n s →
    ∑' x, ProbOracleComp.runWith (oracle2 pM n m) P s x * ind (¬ Good n x.2) ≤
      ((b * s.length + b.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ n)⁻¹ := by
  induction hP with
  | pure a k =>
    intro s hs
    rw [show (pure a : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) = pure a from rfl,
      ProbOracleComp.runWith_pure, tsum_mul_ind, PMF.toOuterMeasure_pure_apply,
      if_neg (show (a, s) ∉ {x : α × _ | ¬ Good n x.2} from fun h => h hs)]
    exact zero_le
  | liftBind q cont k hcont ih =>
    intro s hs
    cases q with
    | inl j =>
      simp only [Sum.elim_inl, add_zero]
      rw [← ProbOracleComp.sample_unifFin, ProbOracleComp.runWith_sample_bind]
      simp only [PMF.bind_apply]
      calc ∑' x, (∑' i, (ProbComp.eval (ProbComp.unifFin j)) i *
            ProbOracleComp.runWith (oracle2 pM n m) (cont i) s x) * ind (¬ Good n x.2)
          = ∑' i, (ProbComp.eval (ProbComp.unifFin j)) i *
              ∑' x, ProbOracleComp.runWith (oracle2 pM n m) (cont i) s x * ind (¬ Good n x.2) := by
            simp only [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
            rw [ENNReal.tsum_comm]
            exact tsum_congr fun i => tsum_congr fun x => by ring
        _ ≤ ∑' i, (ProbComp.eval (ProbComp.unifFin j)) i *
              (((k * s.length + k.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ n)⁻¹) :=
            ENNReal.tsum_le_tsum fun i => by gcongr; exact ih i s hs
        _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    | inr q =>
      simp only [Sum.elim_inr]
      rw [show (OracleComp.query (Sum.inr q) >>= cont :
          ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) =
          ProbOracleComp.query q >>= cont from rfl,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      simp only [PMF.bind_apply]
      set K : ℝ≥0∞ := ((k * (s.length + 1) + k.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ n)⁻¹
      have hy : ∀ y ∈ (oracle2 pM n m q s).support,
          ∑' x, ProbOracleComp.runWith (oracle2 pM n m) (cont y.1) y.2 x * ind (¬ Good n x.2) ≤
            ind (¬ Good n y.2) + K := by
        intro y hmem
        by_cases hg : Good n y.2
        · rw [ind_neg (not_not.mpr hg), zero_add]
          refine (ih y.1 y.2 hg).trans ?_
          have hlen : y.2.length ≤ s.length + 1 := by
            rcases oracle2_support q s y hmem with h | ⟨t, -, -, h⟩ <;> rw [h] <;> simp
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left k hlen) _
        · rw [ind_pos hg]
          exact (tsum_mul_ind_le_one _ _).trans le_self_add
      calc ∑' x, (∑' y, oracle2 pM n m q s y *
            ProbOracleComp.runWith (oracle2 pM n m) (cont y.1) y.2 x) * ind (¬ Good n x.2)
          = ∑' y, oracle2 pM n m q s y *
              ∑' x, ProbOracleComp.runWith (oracle2 pM n m) (cont y.1) y.2 x *
                ind (¬ Good n x.2) := by
            simp only [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
            rw [ENNReal.tsum_comm]
            exact tsum_congr fun i => tsum_congr fun x => by ring
        _ ≤ ∑' y, oracle2 pM n m q s y * (ind (¬ Good n y.2) + K) := by
            refine ENNReal.tsum_le_tsum fun y => ?_
            by_cases hmem : y ∈ (oracle2 pM n m q s).support
            · gcongr; exact hy y hmem
            · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem, zero_mul, zero_mul]
        _ = ∑' y, oracle2 pM n m q s y * ind (¬ Good n y.2) + K := by
            simp only [mul_add]
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ ≤ (s.length : ℝ≥0∞) * (2 ^ n)⁻¹ + K := by gcongr; exact step_bad_le q s hs
        _ = _ := by
            simp only [K]
            rw [← add_mul]
            congr 1
            have : (k + 1).choose 2 = k + k.choose 2 := by
              rw [Nat.choose_succ_succ, Nat.choose_one_right]
            push_cast [this]
            ring

theorem inv2_run (A : Machine 1) (w : List Bool) :
    ∀ x ∈ (A.runWith (oracle2 pM n m) w []).support, Inv2 pM n m x.2 := by
  refine PRFMAC.runWith_support_inv _ (Inv2 pM n m) ?_ _ [] (fun e he => by simp at he)
  intro q s hs y hy
  rcases oracle2_support q s y hy with h | ⟨t, ht, hq, h⟩
  · rw [h]; exact hs
  · rw [h]
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hs e he
    · simp only [List.mem_singleton] at he
      subst he
      exact ⟨hq, ht⟩

end Collision

/-! ### Winning in Game 1 -/

section Win

variable (pM : MAC.Params) (n m : ℕ) (hf : List Bool → List Bool)

/-- The probability that the outcome `x` of a run against `F` wins (Attack Game 6.1's check). -/
noncomputable def win (F : PRF.Funs n m) (x : List Bool × List (List Bool × List Bool)) : ℝ≥0∞ :=
  PRFMAC.winsWith pM (accWith n m (fun z => PMF.pure (hf z)) (PRF.applyFun F)) x.2 x.1 true

/-- **The DUF adversary's event** on Game 2's outcome `x` (the book's `W₂'`): the forgery
`(m, t)` reuses the randomizer of the signed pair `(m_j, t_j)` found first among the signed
pairs, `m ≠ m_j` are messages, and `hf(m) − hf(m_j) = v − v_j` in `Z_{2^m}` (`t = r ++ v`,
`t_j = r ++ v_j`). The triple `(m_j, m, v − v_j)` is a function of `x` alone. -/
def dufEvent (x : List Bool × List (List Bool × List Bool)) : Prop :=
  ∃ mm t, decodeArgs 2 x.1 = some [mm, t] ∧
    ∃ e, x.2.find? (fun e => decide (e.2.take n = t.take n)) = some e ∧ MAC.IsMsg pM mm ∧
      MAC.IsMsg pM e.1 ∧ e.1 ≠ mm ∧
      SigabaNeo.Lattices.Algo.dec m (hf mm) - SigabaNeo.Lattices.Algo.dec m (hf e.1) =
        SigabaNeo.Lattices.Algo.dec m (t.drop n) - SigabaNeo.Lattices.Algo.dec m (e.2.drop n)

variable {pM n m hf}

theorem accF_apply (F : PRF.Funs n m) (x t : List Bool) :
    accWith n m (fun z => PMF.pure (hf z)) (PRF.applyFun F) x t true = ind (Cons n m hf F (x, t)) := by
  unfold accWith
  split_ifs with hl
  · simp only [PMF.pure_bind, PRF.applyFun, PMF.pure_map, PMF.pure_apply]
    by_cases hc : addTag m (hf x) (PRF.funWord (F (PRF.wordFun n (t.take n)))) = t.drop n
    · rw [ind_pos ⟨hl, hc⟩]; simp [hc]
    · rw [ind_neg (fun h => hc h.2)]; simp [hc]
  · rw [ind_neg (fun h => hl h.1), PMF.pure_apply]; simp

/-- A winning outcome decodes to a new consistent forgery on a message. -/
theorem win_le (F : PRF.Funs n m) (x : List Bool × List (List Bool × List Bool)) :
    win pM n m hf F x ≤ ind (∃ mm t, decodeArgs 2 x.1 = some [mm, t] ∧ MAC.IsMsg pM mm ∧
      (mm, t) ∉ x.2 ∧ Cons n m hf F (mm, t)) := by
  unfold win PRFMAC.winsWith
  rcases hd : decodeArgs 2 x.1 with _ | ⟨_ | ⟨mm, _ | ⟨t, _ | ⟨_, _⟩⟩⟩⟩
  all_goals try (simp only [PMF.pure_apply, Bool.true_eq_false, ite_false]; exact zero_le)
  simp only
  split_ifs with hc
  · rw [accF_apply]
    exact ind_mono fun h => ⟨mm, t, rfl, hc.1, hc.2, h⟩
  · simp

theorem card_funs_ne_zero : (Fintype.card (PRF.Funs n m) : ℝ≥0∞) ≠ 0 := by
  have := Fintype.card_pos (α := PRF.Funs n m); exact_mod_cast this.ne'

theorem card_funs_ne_top : (Fintype.card (PRF.Funs n m) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _

/-- **The bound on a good outcome**: averaged over the functions (with the weights), an outcome of
Game 2 without repeated randomizers wins with probability at most `[dufEvent] + 2^{-m}`. -/
theorem inner_le (x : List Bool × List (List Bool × List Bool)) (hinv : Inv2 pM n m x.2)
    (hg : Good n x.2) :
    (Fintype.card (PRF.Funs n m) : ℝ≥0∞)⁻¹ * ∑ F : PRF.Funs n m, weight n m hf F x.2 * win pM n m hf F x ≤
      ind (dufEvent pM n m hf x) + (2 ^ m)⁻¹ := by
  set c := (Fintype.card (PRF.Funs n m) : ℝ≥0∞)
  have hl : ∀ e ∈ x.2, e.2.length = n + m := fun e he => (hinv e he).2
  by_cases hW : ∃ mm t, decodeArgs 2 x.1 = some [mm, t] ∧ MAC.IsMsg pM mm ∧ (mm, t) ∉ x.2 ∧
      t.length = n + m
  · obtain ⟨mm, t, hd, hm, hnot, htl⟩ := hW
    have hwin : ∀ F, win pM n m hf F x ≤ ind (Cons n m hf F (mm, t)) := by
      intro F
      refine (win_le F x).trans (ind_mono ?_)
      rintro ⟨mm', t', hd', -, -, hc⟩
      rw [hd] at hd'
      simp only [Option.some.injEq, List.cons.injEq, and_true] at hd'
      obtain ⟨rfl, rfl⟩ := hd'
      exact hc
    rcases hfind : x.2.find? (fun e => decide (e.2.take n = t.take n)) with _ | e
    · -- a fresh randomizer: guessing `F` at a new point
      have hfresh : ∀ e ∈ x.2, pt n e ≠ pt n (mm, t) := by
        intro e he
        refine pt_ne_of_take_ne (by rw [hl e he]; omega) (by simp only; omega) ?_
        have := List.find?_eq_none.mp hfind e he
        simpa using this
      have hsum := sum_weight_fresh (hf := hf) x.2 hl hg (pt n (mm, t)) hfresh (needed n m hf (mm, t))
      set X := ∑ F : PRF.Funs n m, weight n m hf F x.2 * ind (F (pt n (mm, t)) = needed n m hf (mm, t))
      have h0 : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      have ht : (2 : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      have hX : X = (2 ^ m)⁻¹ * c := by
        calc X = (2 ^ m)⁻¹ * (2 ^ m * X) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]
          _ = (2 ^ m)⁻¹ * c := by rw [hsum]
      calc c⁻¹ * ∑ F : PRF.Funs n m, weight n m hf F x.2 * win pM n m hf F x
          ≤ c⁻¹ * X :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F _ => mul_le_mul_of_nonneg_left
              ((hwin F).trans (ind_mono fun hc => (cons_iff.mp hc).2)) zero_le) zero_le
        _ = (2 ^ m)⁻¹ := by
            rw [hX, ← mul_assoc, mul_comm c⁻¹, mul_assoc, ENNReal.inv_mul_cancel card_funs_ne_zero
              card_funs_ne_top, mul_one]
        _ ≤ _ := le_add_self
    · -- a reused randomizer: the DUF event
      have he : e ∈ x.2 := List.mem_of_find?_eq_some hfind
      have hp : e.2.take n = t.take n := by simpa using List.find?_some hfind
      have hstep : ∀ F, weight n m hf F x.2 * win pM n m hf F x ≤
          weight n m hf F x.2 * ind (dufEvent pM n m hf x) := by
        intro F
        by_cases hw0 : weight n m hf F x.2 = 0
        · rw [hw0, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left ((hwin F).trans (ind_mono fun hc => ?_)) zero_le
        have hce := cons_iff.mp (cons_of_weight_ne_zero hw0 e he)
        have hct := cons_iff.mp hc
        have hpt : pt n e = pt n (mm, t) := by unfold pt; rw [hp]
        have hn : needed n m hf e = needed n m hf (mm, t) := by rw [← hce.2, ← hct.2, hpt]
        have hz := congrArg (SigabaNeo.Lattices.Algo.dec m)
          (PRFMAC.wordFun_inj (length_wordOf _ _) (length_wordOf _ _) hn)
        rw [dec_wordOf, dec_wordOf] at hz
        simp only at hz
        have hel : (e.2.drop n).length = m := by rw [List.length_drop, hl e he]; omega
        have htl' : (t.drop n).length = m := by rw [List.length_drop, htl]; omega
        refine ⟨mm, t, hd, e, hfind, hm, (hinv e he).1, ?_, by linear_combination hz⟩
        intro heq
        apply hnot
        have hdd : e.2.drop n = t.drop n := by
          refine eq_of_dec_eq hel htl' ?_
          rw [heq] at hz
          linear_combination hz
        have : e = (mm, t) := by
          rw [Prod.ext_iff]
          exact ⟨heq, by rw [← List.take_append_drop n e.2, ← List.take_append_drop n t, hp, hdd]⟩
        rw [← this]
        exact he
      calc c⁻¹ * ∑ F : PRF.Funs n m, weight n m hf F x.2 * win pM n m hf F x
          ≤ c⁻¹ * ∑ F : PRF.Funs n m, weight n m hf F x.2 * ind (dufEvent pM n m hf x) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F _ => hstep F) zero_le
        _ = ind (dufEvent pM n m hf x) := by
            rw [← Finset.sum_mul, sum_weight x.2 hl hg, ← mul_assoc, ENNReal.inv_mul_cancel
              card_funs_ne_zero card_funs_ne_top, one_mul]
        _ ≤ _ := le_self_add
  · have hz : ∀ F, win pM n m hf F x = 0 := by
      intro F
      refine le_antisymm ((win_le F x).trans (le_of_eq (ind_neg ?_))) zero_le
      rintro ⟨mm, t, hd, hm, hnot, hc⟩
      exact hW ⟨mm, t, hd, hm, hnot, hc.1⟩
    simp [hz]

end Win

/-! ### Game 1 for a fixed hash function -/

section FixedKey

variable {pM : MAC.Params} {n m : ℕ} {hf : List Bool → List Bool}

/-- **Game 1 with a fixed key `k₁`** (hash function `hf`): averaged over `f ←R Funs`, the adversary
wins with probability at most `C(T, 2)/2^n + Pr₂[dufEvent] + 2^{-m}`, where `Pr₂` is over Game 2,
whose challenger does not read `hf`. -/
theorem fixedKey_le (A : Machine 1) :
    ∑ F : PRF.Funs n m, (Fintype.card (PRF.Funs n m) : ℝ≥0∞)⁻¹ *
        PRFMAC.forgeWith pM (signWith n m (fun x => PMF.pure (hf x)) (PRF.applyFun F))
          (accWith n m (fun x => PMF.pure (hf x)) (PRF.applyFun F)) A true ≤
      ((A.time.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ n)⁻¹ +
        ∑' x, A.runWith (oracle2 pM n m) (MAC.paramsWord pM) [] x * ind (dufEvent pM n m hf x) +
          (2 ^ m)⁻¹ := by
  set c := (Fintype.card (PRF.Funs n m) : ℝ≥0∞)
  set μ2 := A.runWith (oracle2 pM n m) (MAC.paramsWord pM) []
  set ρ : List Bool × List (List Bool × List Bool) → ℝ≥0∞ :=
    fun x => c⁻¹ * ∑ F : PRF.Funs n m, weight n m hf F x.2
  have hc0 := card_funs_ne_zero (n := n) (m := m)
  have hct := card_funs_ne_top (n := n) (m := m)
  -- the game against `F` is Game 2 reweighted
  have hgame : ∀ F : PRF.Funs n m, PRFMAC.forgeWith pM (signWith n m (fun x => PMF.pure (hf x))
      (PRF.applyFun F)) (accWith n m (fun x => PMF.pure (hf x)) (PRF.applyFun F)) A true =
      ∑' x, μ2 x * (weight n m hf F x.2 * win pM n m hf F x) := by
    intro F
    unfold PRFMAC.forgeWith
    rw [PMF.bind_apply]
    refine tsum_congr fun x => ?_
    rw [show A.runWith (PRFMAC.gameOracle pM (signWith n m (fun x => PMF.pure (hf x))
      (PRF.applyFun F))) (MAC.paramsWord pM) [] x = _ from runF_eq F A _ x]
    unfold win
    ring
  have hswap : ∀ g : PRF.Funs n m → List Bool × List (List Bool × List Bool) → ℝ≥0∞,
      ∑ F : PRF.Funs n m, c⁻¹ * ∑' x, μ2 x * g F x = ∑' x, μ2 x * (c⁻¹ * ∑ F, g F x) := by
    intro g
    simp only [← ENNReal.tsum_mul_left, Finset.mul_sum]
    rw [← PRFMAC.tsum_finsum_comm]
    exact tsum_congr fun x => Finset.sum_congr rfl fun F _ => by ring
  -- the reweighted masses of all outcomes and of the good ones
  have hsupp : ∀ x, μ2 x ≠ 0 → Inv2 pM n m x.2 := fun x hx =>
    inv2_run A _ x ((PMF.mem_support_iff _ _).mpr hx)
  have htot : ∑' x, μ2 x * ρ x = 1 := by
    have : ∀ F : PRF.Funs n m, ∑' x, μ2 x * weight n m hf F x.2 = 1 := by
      intro F
      rw [← PMF.tsum_coe (A.runWith (oracleF pM n m hf F) (MAC.paramsWord pM) [])]
      exact tsum_congr fun x => by rw [runF_eq]; ring
    calc ∑' x, μ2 x * ρ x = ∑ F : PRF.Funs n m, c⁻¹ * ∑' x, μ2 x * weight n m hf F x.2 := by
          rw [hswap]
      _ = ∑ _F : PRF.Funs n m, c⁻¹ * 1 := by simp only [this]
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            ENNReal.mul_inv_cancel hc0 hct]
  have hgood : ∀ x, μ2 x * ρ x * ind (Good n x.2) = μ2 x * ind (Good n x.2) := by
    intro x
    by_cases hx : μ2 x = 0
    · rw [hx]; ring
    by_cases hg : Good n x.2
    · have : ρ x = 1 := by
        simp only [ρ]
        rw [sum_weight x.2 (fun e he => (hsupp x hx e he).2) hg, ENNReal.inv_mul_cancel hc0 hct]
      rw [this, mul_one]
    · rw [ind_neg hg]; ring
  set G := ∑' x, μ2 x * ind (Good n x.2)
  have hG : G ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_mul_ind_le_one _ _)
  have hsplit : ∀ f : List Bool × List (List Bool × List Bool) → ℝ≥0∞,
      ∑' x, f x = ∑' x, f x * ind (¬ Good n x.2) + ∑' x, f x * ind (Good n x.2) := by
    intro f
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun x => ?_
    by_cases hg : Good n x.2
    · rw [ind_pos hg, ind_neg (not_not.mpr hg)]; ring
    · rw [ind_pos hg, ind_neg hg]; ring
  -- Pr₁[bad] = Pr₂[bad]
  have hbad : ∑' x, μ2 x * ρ x * ind (¬ Good n x.2) = ∑' x, μ2 x * ind (¬ Good n x.2) := by
    have h1 : ∑' x, μ2 x * ρ x * ind (¬ Good n x.2) + G = 1 := by
      rw [← htot, hsplit (fun x => μ2 x * ρ x)]
      congr 1
      exact tsum_congr fun x => (hgood x).symm
    have h2 : ∑' x, μ2 x * ind (¬ Good n x.2) + G = 1 := by
      rw [← PMF.tsum_coe μ2, hsplit (fun x => μ2 x)]
    rw [ENNReal.eq_sub_of_add_eq hG h1, ENNReal.eq_sub_of_add_eq hG h2]
  have hcoll : ∑' x, μ2 x * ind (¬ Good n x.2) ≤ ((A.time.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ n)⁻¹ := by
    have := bad_le (pM := pM) (n := n) (m := m) (A.machine.runOracle A.time (MAC.paramsWord pM)) A.time
      (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1 [] List.nodup_nil
    simp only [List.length_nil, mul_zero, zero_add] at this
    exact this
  -- pointwise bound
  have hpt : ∀ x, μ2 x * (c⁻¹ * ∑ F : PRF.Funs n m, weight n m hf F x.2 * win pM n m hf F x) ≤
      μ2 x * ρ x * ind (¬ Good n x.2) + μ2 x * ind (dufEvent pM n m hf x) + μ2 x * (2 ^ m)⁻¹ := by
    intro x
    by_cases hx : μ2 x = 0
    · rw [hx]; simp
    by_cases hg : Good n x.2
    · rw [ind_neg (not_not.mpr hg), mul_zero, zero_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (inner_le x (hsupp x hx) hg) zero_le
    · rw [ind_pos hg, mul_one, add_assoc]
      refine le_trans ?_ le_self_add
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
      refine Finset.sum_le_sum fun F _ => ?_
      calc weight n m hf F x.2 * win pM n m hf F x ≤ weight n m hf F x.2 * 1 :=
            mul_le_mul_of_nonneg_left
              (by unfold win; exact PMF.coe_le_one _ _) zero_le
        _ = _ := mul_one _
  calc ∑ F : PRF.Funs n m, c⁻¹ * PRFMAC.forgeWith pM (signWith n m (fun x => PMF.pure (hf x))
          (PRF.applyFun F)) (accWith n m (fun x => PMF.pure (hf x)) (PRF.applyFun F)) A true
      = ∑' x, μ2 x * (c⁻¹ * ∑ F : PRF.Funs n m, weight n m hf F x.2 * win pM n m hf F x) := by
        simp only [hgame]
        exact hswap _
    _ ≤ ∑' x, (μ2 x * ρ x * ind (¬ Good n x.2) + μ2 x * ind (dufEvent pM n m hf x) +
          μ2 x * (2 ^ m)⁻¹) := ENNReal.tsum_le_tsum hpt
    _ = ∑' x, μ2 x * ρ x * ind (¬ Good n x.2) + ∑' x, μ2 x * ind (dufEvent pM n m hf x) +
          (2 ^ m)⁻¹ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := by rw [hbad]; gcongr

end FixedKey

/-! ### Games 1–2 with a random key `k₁`: the DUF -/

/-- `H` is deterministic: `H(k₁, m)` is a point mass for every key and message. -/
def HashDet (pH : UHF.DUFParams) (hImpl : Impl UHF.sig) : Prop :=
  ∀ k x : List Bool, ∃ y, UHF.hash hImpl (UHF.dufParamsWord pH) k x = PMF.pure y

open Classical in
/-- The digest `H(k₁, m)` of a deterministic hash, as a function. -/
noncomputable def hashFun (pH : UHF.DUFParams) (hImpl : Impl UHF.sig) (k x : List Bool) :
    List Bool :=
  if h : ∃ y, UHF.hash hImpl (UHF.dufParamsWord pH) k x = PMF.pure y then Classical.choose h
  else []

theorem hashK_eq {pH : UHF.DUFParams} {hImpl : Impl UHF.sig} (hdet : HashDet pH hImpl)
    (k : List Bool) : hashK pH hImpl k = fun x => PMF.pure (hashFun pH hImpl k x) := by
  funext x
  have h := hdet k x
  unfold hashFun
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem prob_true (μ : PMF Bool) : prob μ (fun b => b = true) = (μ true).toReal := by
  unfold prob
  have hset : {b : Bool | b = true} = {true} := rfl
  rw [hset, PMF.toOuterMeasure_apply_singleton]

section DUF

variable {pM : MAC.Params} {pF : PRF.Params} {hashKeyLen : ℕ} {eps : ℚ} {hImpl : Impl UHF.sig}

/-- The probability of the DUF event `H(k₁, m₁) − H(k₁, m₀) = δ` over `k₁ ←R {0,1}^κ_H`. -/
theorem differenceLaw_apply (hdet : HashDet (dufParams pM pF hashKeyLen eps) hImpl)
    (m₀ m₁ : List Bool) (δ : ZMod (2 ^ pF.outLen)) :
    UHF.differenceLaw (dufParams pM pF hashKeyLen eps) hImpl m₀ m₁ δ true =
      ∑' k, uniformWord hashKeyLen k *
        ind (SigabaNeo.Lattices.Algo.dec pF.outLen (hashFun (dufParams pM pF hashKeyLen eps) hImpl k m₁) -
          SigabaNeo.Lattices.Algo.dec pF.outLen
            (hashFun (dufParams pM pF hashKeyLen eps) hImpl k m₀) = δ) := by
  unfold UHF.differenceLaw
  rw [PMF.bind_apply]
  refine tsum_congr fun k => ?_
  have e : UHF.hash hImpl (UHF.dufParamsWord (dufParams pM pF hashKeyLen eps)) k =
      hashK (dufParams pM pF hashKeyLen eps) hImpl k := rfl
  rw [e, hashK_eq hdet, PMF.pure_bind, PMF.pure_map, PMF.pure_apply]
  congr 1
  have hdg : ∀ w, UHF.digest (dufParams pM pF hashKeyLen eps).modulus w =
      SigabaNeo.Lattices.Algo.dec pF.outLen w := fun w => digest_eq_dec pF.outLen w
  have hPQ : UHF.digest (dufParams pM pF hashKeyLen eps).modulus
        (hashFun (dufParams pM pF hashKeyLen eps) hImpl k m₁) -
      UHF.digest (dufParams pM pF hashKeyLen eps).modulus
        (hashFun (dufParams pM pF hashKeyLen eps) hImpl k m₀) = δ ↔
      SigabaNeo.Lattices.Algo.dec pF.outLen (hashFun (dufParams pM pF hashKeyLen eps) hImpl k m₁) -
        SigabaNeo.Lattices.Algo.dec pF.outLen
          (hashFun (dufParams pM pF hashKeyLen eps) hImpl k m₀) = δ := by
    rw [hdg, hdg]
    exact Iff.rfl
  by_cases hc : SigabaNeo.Lattices.Algo.dec pF.outLen
      (hashFun (dufParams pM pF hashKeyLen eps) hImpl k m₁) -
    SigabaNeo.Lattices.Algo.dec pF.outLen (hashFun (dufParams pM pF hashKeyLen eps) hImpl k m₀) = δ
  · rw [ind_pos hc, if_pos]
    exact Eq.symm (@decide_eq_true _ (ZMod.decidableEq _ _ _) (hPQ.mpr hc))
  · rw [ind_neg hc, if_neg]
    exact fun h => hc (hPQ.mp (@of_decide_eq_true _ (ZMod.decidableEq _ _ _) h.symm))

/-- **The DUF bound on Game 2's transcript**: for every outcome `x` of Game 2, the DUF event
holds for at most a fraction `ε` of the keys `k₁` (the book's `Pr[W₂'] ≤ DUFadv[B_H, H] ≤ ε`). -/
theorem avg_duf (hdet : HashDet (dufParams pM pF hashKeyLen eps) hImpl)
    (hDUF : UHF.EpsDUF (dufParams pM pF hashKeyLen eps) hImpl)
    (x : List Bool × List (List Bool × List Bool)) :
    ∑' k, uniformWord hashKeyLen k *
        ind (dufEvent pM pF.inLen pF.outLen (hashFun (dufParams pM pF hashKeyLen eps) hImpl k) x) ≤
      ENNReal.ofReal eps := by
  set pH := dufParams pM pF hashKeyLen eps
  by_cases hex : ∃ k, dufEvent pM pF.inLen pF.outLen (hashFun pH hImpl k) x
  · obtain ⟨k₀, mm, t, hd, e, hfind, hmm, he1, hne, -⟩ := hex
    set δ : ZMod (2 ^ pF.outLen) := SigabaNeo.Lattices.Algo.dec pF.outLen (t.drop pF.inLen) -
      SigabaNeo.Lattices.Algo.dec pF.outLen (e.2.drop pF.inLen)
    have hle : ∀ k, ind (dufEvent pM pF.inLen pF.outLen (hashFun pH hImpl k) x) ≤
        ind (SigabaNeo.Lattices.Algo.dec pF.outLen (hashFun pH hImpl k mm) -
          SigabaNeo.Lattices.Algo.dec pF.outLen (hashFun pH hImpl k e.1) = δ) := by
      intro k
      refine ind_mono ?_
      rintro ⟨mm', t', hd', e', hfind', -, -, -, heq⟩
      rw [hd] at hd'
      simp only [Option.some.injEq, List.cons.injEq, and_true] at hd'
      obtain ⟨rfl, rfl⟩ := hd'
      rw [hfind] at hfind'
      cases hfind'
      exact heq
    have hD := hDUF e.1 mm he1 hmm hne δ
    rw [prob_true] at hD
    calc ∑' k, uniformWord hashKeyLen k *
          ind (dufEvent pM pF.inLen pF.outLen (hashFun pH hImpl k) x)
        ≤ ∑' k, uniformWord hashKeyLen k *
          ind (SigabaNeo.Lattices.Algo.dec pF.outLen (hashFun pH hImpl k mm) -
            SigabaNeo.Lattices.Algo.dec pF.outLen (hashFun pH hImpl k e.1) = δ) :=
          ENNReal.tsum_le_tsum fun k => mul_le_mul_of_nonneg_left (hle k) zero_le
      _ = UHF.differenceLaw pH hImpl e.1 mm δ true := (differenceLaw_apply hdet e.1 mm δ).symm
      _ ≤ ENNReal.ofReal eps := by
          rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal hD
  · push_neg at hex
    have : ∀ k, uniformWord hashKeyLen k *
        ind (dufEvent pM pF.inLen pF.outLen (hashFun pH hImpl k) x) = 0 := fun k => by
      rw [ind_neg (hex k), mul_zero]
    simp only [this, tsum_zero]
    exact zero_le

/-- **Games 1–2**: against `f ←R Funs[{0,1}^n, {0,1}^m]` and `k₁ ←R {0,1}^κ_H`, every adversary
wins with probability at most `C(T, 2)/2^n + ε + 2^{-m}` (`T = A.time`). -/
theorem ideal_le (hdet : HashDet (dufParams pM pF hashKeyLen eps) hImpl)
    (hDUF : UHF.EpsDUF (dufParams pM pF hashKeyLen eps) hImpl) (A : Machine 1) :
    ((PRF.idealFun pF).bind fun g =>
        gameWith pM (dufParams pM pF hashKeyLen eps) pF.inLen pF.outLen hImpl g A) true ≤
      ((A.time.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ pF.inLen)⁻¹ + ENNReal.ofReal eps +
        (2 ^ pF.outLen)⁻¹ := by
  set pH := dufParams pM pF hashKeyLen eps
  set n := pF.inLen
  set m := pF.outLen
  set c := (Fintype.card (PRF.Funs n m) : ℝ≥0∞)
  set μ2 := A.runWith (oracle2 pM n m) (MAC.paramsWord pM) []
  set Cb := ((A.time.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ n)⁻¹
  rw [PRF.idealFun, PMF.bind_map, PMF.bind_apply, tsum_fintype]
  simp only [Function.comp, Cslib.Probability.PMF.uniformOfFintype_apply]
  calc ∑ F : PRF.Funs n m, c⁻¹ * (gameWith pM pH n m hImpl (PRF.applyFun F) A) true
      = ∑' k, uniformWord pH.keyLen k * ∑ F : PRF.Funs n m, c⁻¹ *
          PRFMAC.forgeWith pM (signWith n m (fun x => PMF.pure (hashFun pH hImpl k x))
            (PRF.applyFun F)) (accWith n m (fun x => PMF.pure (hashFun pH hImpl k x))
              (PRF.applyFun F)) A true := by
        simp only [gameWith, PMF.bind_apply, hashK_eq hdet]
        simp only [← ENNReal.tsum_mul_left, Finset.mul_sum]
        rw [← PRFMAC.tsum_finsum_comm]
        exact tsum_congr fun k => Finset.sum_congr rfl fun F _ => by ring
    _ ≤ ∑' k, uniformWord pH.keyLen k * (Cb + ∑' x, μ2 x *
          ind (dufEvent pM n m (hashFun pH hImpl k) x) + (2 ^ m)⁻¹) :=
        ENNReal.tsum_le_tsum fun k => mul_le_mul_of_nonneg_left (fixedKey_le A) zero_le
    _ = Cb + ∑' x, μ2 x * ∑' k, uniformWord pH.keyLen k *
          ind (dufEvent pM n m (hashFun pH hImpl k) x) + (2 ^ m)⁻¹ := by
        simp only [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
          PMF.tsum_coe, one_mul, one_mul]
        congr 2
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun x => tsum_congr fun k => by ring
    _ ≤ Cb + ∑' x, μ2 x * ENNReal.ofReal eps + (2 ^ m)⁻¹ := by
        gcongr with x
        exact avg_duf hdet hDUF x
    _ = Cb + ENNReal.ofReal eps + (2 ^ m)⁻¹ := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Games 1–2 as a real probability. -/
theorem prob_ideal_le (hdet : HashDet (dufParams pM pF hashKeyLen eps) hImpl)
    (hDUF : UHF.EpsDUF (dufParams pM pF hashKeyLen eps) hImpl) (heps : 0 ≤ eps) (A : Machine 1) :
    prob ((PRF.idealFun pF).bind fun g =>
        gameWith pM (dufParams pM pF hashKeyLen eps) pF.inLen pF.outLen hImpl g A) (· = true) ≤
      (A.time.choose 2 : ℝ) / 2 ^ pF.inLen + eps + (1 / 2) ^ pF.outLen := by
  rw [prob_true]
  have h := ideal_le hdet hDUF A
  have hI : ∀ k : ℕ, ((2 : ℝ≥0∞) ^ k)⁻¹ ≠ ⊤ := fun k =>
    ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by norm_num))
  have hCb : ((A.time.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ pF.inLen)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hI _)
  have hne : ((A.time.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ pF.inLen)⁻¹ + ENNReal.ofReal eps +
      (2 ^ pF.outLen)⁻¹ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hCb, ENNReal.ofReal_ne_top⟩, hI _⟩
  refine (ENNReal.toReal_mono hne h).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hCb, ENNReal.ofReal_ne_top⟩) (hI _),
    ENNReal.toReal_add hCb ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal
      (by exact_mod_cast heps), ENNReal.toReal_natCast, ENNReal.toReal_ofNat, div_eq_mul_inv,
    one_div, inv_pow]

end DUF

/-! ### Theorem 7.9 -/

section Main

variable {pM : MAC.Params} {pF : PRF.Params} {hashKeyLen : ℕ} {eps : ℚ} {hImpl : Impl UHF.sig}
  {fImpl : Impl PRF.sig} {impl : Impl MAC.sig}

/-- **The bound (7.24) of Theorem 7.9**:
`MACadv[A, I_CW] ≤ PRFadv[B, F] + C(T, 2)/2^n + ε + 2^{-m}` (`T = A.time`) for a PRF adversary
`B` with the reduction law. -/
theorem macAdv_le (h : IsCWImpl pM (dufParams pM pF hashKeyLen eps) pF hImpl fImpl impl)
    (hkey : pM.keyLen = hashKeyLen + pF.keyLen) (hWF : PRF.WellFormed pF fImpl)
    (hdetF : ∀ k x, ∃ y, PRF.eval pF fImpl k x = PMF.pure y)
    (hdetH : HashDet (dufParams pM pF hashKeyLen eps) hImpl)
    (hDUF : UHF.EpsDUF (dufParams pM pF hashKeyLen eps) hImpl) (heps : 0 ≤ eps) (A B : Machine 1)
    (hB : ReductionLaw pM (dufParams pM pF hashKeyLen eps) pF hImpl A B) :
    prob (MAC.forgeExp pM impl A) (· = true) ≤
      |outputsOne (PRF.prfExp pF (PRF.realFun pF fImpl) B) -
          outputsOne (PRF.prfExp pF (PRF.idealFun pF) B)| +
        ((A.time.choose 2 : ℝ) / 2 ^ pF.inLen + eps + (1 / 2) ^ pF.outLen) := by
  rw [forgeExp_eq_real pM _ pF hImpl fImpl impl h hkey A,
    ← outputsOne_prfExp pM _ pF hImpl A B hB _ (PRFMAC.detFun_real pF fImpl hWF hdetF)]
  have hi : outputsOne (PRF.prfExp pF (PRF.idealFun pF) B) ≤
      (A.time.choose 2 : ℝ) / 2 ^ pF.inLen + eps + (1 / 2) ^ pF.outLen := by
    rw [outputsOne_prfExp pM _ pF hImpl A B hB _ (PRFMAC.detFun_ideal pF)]
    exact prob_ideal_le hdetH hDUF heps A
  have := le_abs_self (outputsOne (PRF.prfExp pF (PRF.realFun pF fImpl) B) -
    outputsOne (PRF.prfExp pF (PRF.idealFun pF) B))
  linarith

theorem prob_le_one (μ : PMF Bool) : prob μ (· = true) ≤ 1 := by
  rw [prob_true]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)

/-- **Theorem 7.9 in bits, given the reduction.** If `F` is well formed, deterministic and secure
with `λ'` bits, `H` is a deterministic `ε`-DUF over `Z_{2^m}`, and every MAC adversary `A` has a
PRF adversary `B` with the reduction law and `cost B ≤ C · cost A`, then `I_CW` is a secure MAC
with `λ` bits as soon as `2^(2λ + 4) · C ≤ 2^λ'`, `2^(λ + 2) · ε ≤ 1`, `λ + 2 ≤ m` (tags `v` of
`m` bits) and `2λ + 1 ≤ n` (randomizers of `n` bits: the birthday bound). -/
theorem secure_of_reduction (h : IsCWImpl pM (dufParams pM pF hashKeyLen eps) pF hImpl fImpl impl)
    (hkey : pM.keyLen = hashKeyLen + pF.keyLen) (hWF : PRF.WellFormed pF fImpl)
    (hdetF : ∀ k x, ∃ y, PRF.eval pF fImpl k x = PMF.pure y)
    (hdetH : HashDet (dufParams pM pF hashKeyLen eps) hImpl)
    (hDUF : UHF.EpsDUF (dufParams pM pF hashKeyLen eps) hImpl) (heps : 0 ≤ eps)
    (hSec : PRF.Secure pF fImpl) (C : ℕ)
    (hC : 2 ^ (2 * pM.secBits + 4) * C ≤ 2 ^ pF.secBits)
    (hε : 2 ^ (pM.secBits + 2) * eps ≤ 1) (hm : pM.secBits + 2 ≤ pF.outLen)
    (hn : 2 * pM.secBits + 1 ≤ pF.inLen)
    (hred : ∀ A : Machine 1, ∃ B : Machine 1,
      ReductionLaw pM (dufParams pM pF hashKeyLen eps) pF hImpl A B ∧ B.cost ≤ C * A.cost) :
    MAC.Secure pM impl := by
  intro A
  obtain ⟨B, hB, hc⟩ := hred A
  have hadv := macAdv_le h hkey hWF hdetF hdetH hDUF heps A B hB
  set l := pM.secBits
  set a := outputsOne (PRF.prfExp pF (PRF.realFun pF fImpl) B) -
    outputsOne (PRF.prfExp pF (PRF.idealFun pF) B)
  set P := prob (MAC.forgeExp pM impl A) (· = true)
  set c : ℝ := (A.cost : ℝ) with hcdef
  set T : ℝ := (A.time : ℝ) with hTdef
  have hc1 : (1 : ℝ) ≤ c := by rw [hcdef]; exact_mod_cast Machine.one_le_cost A
  have hTc : T ≤ c := by
    rw [hTdef, hcdef]; exact_mod_cast (show A.time ≤ A.cost from Nat.le_add_right _ _)
  have hT0 : 0 ≤ T := by rw [hTdef]; positivity
  have hpow : (0 : ℝ) < 2 ^ l := by positivity
  unfold WinBits
  by_cases hbig : (2 : ℝ) ^ l ≤ c
  · calc (2 : ℝ) ^ l * P ≤ 2 ^ l * 1 :=
          mul_le_mul_of_nonneg_left (prob_le_one _) hpow.le
      _ ≤ c := by rw [mul_one]; exact hbig
  push_neg at hbig
  -- the PRF term
  have hsec : (2 : ℝ) ^ pF.secBits * a ^ 2 ≤ C * c := by
    have h1 := hSec B
    unfold IndistBits at h1
    exact h1.trans (by rw [hcdef]; exact_mod_cast hc)
  have hCpos : (0 : ℝ) < C := by
    have h1 : 1 ≤ B.cost := Machine.one_le_cost _
    have : 0 < C * A.cost := by omega
    exact_mod_cast Nat.pos_of_mul_pos_right this
  have hC' : (2 : ℝ) ^ (2 * l) * 16 * C ≤ 2 ^ pF.secBits := by
    have := (Nat.cast_le (α := ℝ)).mpr hC
    push_cast at this
    rw [pow_add] at this
    linarith
  have k1 : (2 : ℝ) ^ (2 * l) * 16 * a ^ 2 ≤ c := by
    have h1 : (2 : ℝ) ^ (2 * l) * 16 * a ^ 2 * C ≤ c * C := by
      have := mul_le_mul_of_nonneg_right hC' (sq_nonneg a)
      nlinarith
    exact le_of_mul_le_mul_right h1 hCpos
  have kA : 4 * 2 ^ l * |a| ≤ c := by
    have hsq : (4 * 2 ^ l * |a|) ^ 2 ≤ c ^ 2 := by
      have e : (4 * (2 : ℝ) ^ l * |a|) ^ 2 = (2 : ℝ) ^ (2 * l) * 16 * a ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, ← pow_mul, mul_comm l 2]
        ring
      rw [e]
      nlinarith
    have hnn : 0 ≤ 4 * (2 : ℝ) ^ l * |a| := by positivity
    nlinarith
  -- the DUF term
  have kE : 4 * 2 ^ l * (eps : ℝ) ≤ 1 := by
    have : ((2 ^ (l + 2) * eps : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hε
    push_cast at this
    rw [pow_add] at this
    linarith
  -- the guessing term
  have kG : 4 * 2 ^ l * (1 / 2 : ℝ) ^ pF.outLen ≤ 1 := by
    have h1 : ((1 : ℝ) / 2) ^ pF.outLen ≤ (1 / 2) ^ (l + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have h3 : (2 : ℝ) ^ l * (1 / 2) ^ l = 1 := by rw [← mul_pow]; norm_num
    have h2 : 4 * (2 : ℝ) ^ l * (1 / 2) ^ (l + 2) = 1 := by
      calc 4 * (2 : ℝ) ^ l * (1 / 2) ^ (l + 2) = 4 * (1 / 2) ^ 2 * (2 ^ l * (1 / 2) ^ l) := by
            ring
        _ = 1 := by rw [h3]; norm_num
    calc _ ≤ 4 * (2 : ℝ) ^ l * (1 / 2) ^ (l + 2) := by gcongr
      _ = 1 := h2
  -- the birthday term
  have kB : 4 * 2 ^ l * ((A.time.choose 2 : ℝ) / 2 ^ pF.inLen) ≤ c := by
    have hch : (A.time.choose 2 : ℝ) * 2 ≤ T * T := by
      rw [hTdef]
      have : A.time.choose 2 * 2 ≤ A.time * A.time := by
        rw [Nat.choose_two_right]
        calc A.time * (A.time - 1) / 2 * 2 ≤ A.time * (A.time - 1) := Nat.div_mul_le_self _ _
          _ ≤ A.time * A.time := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact_mod_cast this
    have hTT : T * T ≤ c * 2 ^ l := by nlinarith
    have hn' : (2 : ℝ) ^ (2 * l + 1) ≤ 2 ^ pF.inLen := pow_le_pow_right₀ (by norm_num) hn
    have hpn : (0 : ℝ) < 2 ^ pF.inLen := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpn]
    calc 4 * 2 ^ l * (A.time.choose 2 : ℝ) = 2 * 2 ^ l * ((A.time.choose 2 : ℝ) * 2) := by ring
      _ ≤ 2 * 2 ^ l * (c * 2 ^ l) :=
          mul_le_mul_of_nonneg_left (hch.trans hTT) (by positivity)
      _ = c * 2 ^ (2 * l + 1) := by rw [pow_succ, show 2 * l = l + l by ring, pow_add]; ring
      _ ≤ c * 2 ^ pF.inLen := by gcongr
  have hsum : 4 * 2 ^ l * P ≤ 4 * c := by
    calc 4 * 2 ^ l * P ≤ 4 * 2 ^ l * (|a| + ((A.time.choose 2 : ℝ) / 2 ^ pF.inLen + eps +
          (1 / 2) ^ pF.outLen)) := mul_le_mul_of_nonneg_left hadv (by positivity)
      _ = 4 * 2 ^ l * |a| + 4 * 2 ^ l * ((A.time.choose 2 : ℝ) / 2 ^ pF.inLen) +
          4 * 2 ^ l * (eps : ℝ) + 4 * 2 ^ l * (1 / 2) ^ pF.outLen := by ring
      _ ≤ c + c + c + c := by linarith
      _ = 4 * c := by ring
  linarith

/-- **Correctness**: an implementation with the laws of `I_CW`, for deterministic `H` and `F`, is
correct. -/
theorem correct_of_isCWImpl (h : IsCWImpl pM (dufParams pM pF hashKeyLen eps) pF hImpl fImpl impl)
    (hdetF : ∀ k x, ∃ y, PRF.eval pF fImpl k x = PMF.pure y)
    (hdetH : HashDet (dufParams pM pF hashKeyLen eps) hImpl) : MAC.Correct pM impl := by
  intro k x hk hx
  set pH := dufParams pM pF hashKeyLen eps
  have hacc : MAC.accepts pM impl k x = accWith pF.inLen pF.outLen
      (hashK pH hImpl (k.take pH.keyLen)) (PRF.eval pF fImpl (k.drop pH.keyLen)) x :=
    funext (h k hk x hx).2
  unfold MAC.honestLaw
  rw [(h k hk x hx).1, hacc, hashK_eq hdetH]
  have : (signWith pF.inLen pF.outLen (fun x => PMF.pure (hashFun pH hImpl (k.take pH.keyLen) x))
      (PRF.eval pF fImpl (k.drop pH.keyLen)) x).bind
      (accWith pF.inLen pF.outLen (fun x => PMF.pure (hashFun pH hImpl (k.take pH.keyLen) x))
        (PRF.eval pF fImpl (k.drop pH.keyLen)) x) = PMF.pure true := by
    unfold signWith
    rw [PMF.bind_bind]
    conv_rhs => rw [← PMF.bind_const (uniformWord pF.inLen) (PMF.pure true)]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hr' := BitString.length_of_mem_support_uniformList hr
    obtain ⟨y, hy⟩ := hdetF (k.drop pH.keyLen) r
    rw [PMF.pure_bind, hy, PMF.pure_map, PMF.pure_bind]
    unfold accWith
    rw [if_pos (by rw [List.length_append, hr', length_addTag]), List.take_left' hr',
      List.drop_left' hr', hy, PMF.pure_bind, PMF.pure_map]
    simp
  rw [this]
  exact PMF.pure_apply_self true

end Main

/-- The message space of a MAC with `msgLens ∋ ℓ` is not empty (the word `0^ℓ`). -/
theorem isMsg_replicate (pM : MAC.Params) (ℓ : ℕ) (h : ℓ ∈ pM.msgLens) :
    MAC.IsMsg pM (List.replicate ℓ false) := by
  show (List.replicate ℓ false).length ∈ pM.msgLens
  rw [List.length_replicate]; exact h

end CarterWegman

end Foundations
