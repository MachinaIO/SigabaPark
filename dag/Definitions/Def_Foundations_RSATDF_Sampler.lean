import Definitions.Def_Foundations_Impl_RSA
import SigabaNeoStd.Machines.Prog.Machine
import SigabaNeoStd.Lattices.Algo.Words
import Mathlib.FieldTheory.Finite.Basic

/-!
# The RSA rejection sampler: its law, its domination by `RSAGen`, and the primality obligation

This file isolates the **probabilistic content** of the obligation
`Foundations.RSATDF.machines_exist` (`Def_Foundations_Impl_RSA`) from its **machine content**.

## The ideal sampler (`idealTriples`)

`tryLoop cand S T`: at most `T` rounds of "draw `c ← cand`; if `c ∈ S` output `some c`"; `none` if
every round failed. With it, the law that the RSA trapdoor machines are meant to have:

* `p ← tryLoop primeCand (goodPrimes ℓ e) T` (`primeCand ℓ`: `ℓ − 1` fair coins under a set top
  bit, uniform on `[2^{ℓ−1}, 2^ℓ)`); on `none` the fixed key `fb`;
* `q ← tryLoop primeCand (goodPrimes ℓ e \ {p}) T`; on `none` the fixed key `fb`;
* `n = pq`, `x ← tryLoop (uniform on [0, 2^{2ℓ})) [0, n) T`, `0` on `none`;
* output `(natWord (2ℓ) n, natWord (2ℓ) (x^e mod n), natWord (2ℓ) x)` (`triple`).

**`idealTriples_dominated`** (proved here): for `ℓ ≥ 1` and a nonempty `primePairs ℓ e`, for every
`T` and every fallback `fb`,

  `Dominated (idealTriples rp T fb) (rsaTriples rp h) 1 (rsaFail rp T)`,

exactly the domination asked by `machines_exist`. The proof: a rejection loop is dominated by the
uniform law on its target set with defect `(1 − |S| κ)^T` at `none` (`tryLoop_dominated`, `κ` the
candidate probability of each target), domination is preserved by `map` (`dominated_map`) and by
`bind` with added defects (`dominated_bind`), `modLaw` factors as "`p` uniform, then `q` uniform
among the others" (`modLaw_eq_bind`), and the three defects are bounded by
`(1 − (g − 1)/2^{ℓ−1})^T` (twice) and `(3/4)^T` (`n ≥ 2^{2ℓ−2}`).

## Feasibility of `machines_exist`: an exact primality test is unavoidable

`TDF.Correct` quantifies over **every** key in the support of `G`. A key with a composite factor
breaks `I(sk, F(pk, x)) = x` in general, so `G` may never output a composite on any coin sequence;
and the defect `rsaFail` leaves (in the `q`-loop) no slack at all for rejecting good primes. So the
machines need a **polynomial-time primality test that never accepts a composite**. The classical
probabilistic Miller–Rabin test does not qualify (it accepts composites with positive probability,
which breaks `Correct`, whatever the defect allows), and trial division is exponential in `ℓ`.

The obligation is nevertheless satisfiable without AKS: the implementation may depend on `ℓ`, so a
**Miller–Rabin test with hard-wired bases** is exact. If at most half of the bases of every odd
composite are strong liars (`MRLiarsHalf`, Rabin's bound weakened to `1/2`), then a counting
argument gives, for every `ℓ`, a set of `O(ℓ)` bases containing a witness for every odd composite
below `2^ℓ` (`MRBases`). With such a set, Miller–Rabin is an exact test built from the modular
exponentiation of `Def_Foundations_ModArith` (`powModP`). `PrimalityProg` states the resulting
program (a coin-free tape program deciding primality of `ℓ`-bit words in time polynomial in `ℓ`).

`mrLiar_of_prime` (proved here): a prime has no witness, so the hard-wired test accepts every
prime.

## The decomposition into theorem nodes

* `Foundations.RSATDF.machines_exist` follows from `Foundations.RSATDF.primality_prog`,
  `Foundations.RSATDF.machines_of_primality` (machines whose law of `(pk, y, x)` is exactly
  `idealTriples`, given `PrimalityProg`) and `idealTriples_dominated`.
* `Foundations.RSATDF.primality_prog` follows from `Foundations.RSATDF.mr_liars_half`
  (`MRLiarsHalf`, number theory), `Foundations.RSATDF.mr_bases_of_liars_half`
  (`MRLiarsHalf → MRBasesExist`, counting) and `Foundations.RSATDF.primality_prog_of_bases`
  (`MRBasesExist → PrimalityProg`, a tape program built on `powModP`).
-/

namespace Foundations

open SigabaNeo
open scoped ENNReal

namespace RSATDF

open NumberKit RSA

/-! ### Rejection loops -/

section Loop

variable {α : Type} [DecidableEq α]

/-- One round of a rejection loop: draw `c ← cand`; keep it if `c ∈ S`, otherwise continue with
`μ`. -/
noncomputable def tryStep (cand : PMF α) (S : Finset α) (μ : PMF (Option α)) : PMF (Option α) :=
  cand.bind fun c => if c ∈ S then PMF.pure (some c) else μ

/-- **A rejection loop with `T` tries**: `some c` for the first candidate `c ∈ S`, `none` if all
`T` candidates fail. -/
noncomputable def tryLoop (cand : PMF α) (S : Finset α) (T : ℕ) : PMF (Option α) :=
  (tryStep cand S)^[T] (PMF.pure none)

theorem tryLoop_zero (cand : PMF α) (S : Finset α) : tryLoop cand S 0 = PMF.pure none := rfl

theorem tryLoop_succ (cand : PMF α) (S : Finset α) (T : ℕ) :
    tryLoop cand S (T + 1) = tryStep cand S (tryLoop cand S T) :=
  Function.iterate_succ_apply' _ _ _

/-- The mass of the rejected candidates. -/
noncomputable def rejMass (cand : PMF α) (S : Finset α) : ℝ≥0∞ :=
  ∑' c, if c ∈ S then 0 else cand c

theorem tryStep_apply (cand : PMF α) (S : Finset α) (μ : PMF (Option α)) (z : Option α) :
    tryStep cand S μ z =
      (∑' c, if c ∈ S then cand c * (PMF.pure (some c) : PMF (Option α)) z else 0) +
        rejMass cand S * μ z := by
  rw [tryStep, PMF.bind_apply, rejMass, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  refine tsum_congr fun c => ?_
  split_ifs <;> simp

/-- The accepted candidates have total mass `|S| κ` if each has mass `κ`. -/
theorem card_mul_add_rejMass (cand : PMF α) (S : Finset α) (κ : ℝ≥0∞)
    (hκ : ∀ a ∈ S, cand a = κ) : (S.card : ℝ≥0∞) * κ + rejMass cand S = 1 := by
  have h1 : ∑' c, cand c = 1 := cand.tsum_coe
  have hsplit : ∑' c, cand c =
      (∑' c, if c ∈ S then cand c else 0) + rejMass cand S := by
    rw [rejMass, ← ENNReal.tsum_add]
    exact tsum_congr fun c => by split_ifs <;> simp
  have hS : (∑' c, if c ∈ S then cand c else 0) = (S.card : ℝ≥0∞) * κ := by
    rw [tsum_eq_sum (s := S) (fun c hc => by simp [hc])]
    rw [Finset.sum_congr rfl (fun c hc => by rw [if_pos hc, hκ c hc])]
    simp
  rw [← hS, ← hsplit, h1]

theorem tryLoop_none (cand : PMF α) (S : Finset α) (T : ℕ) :
    tryLoop cand S T none = rejMass cand S ^ T := by
  induction T with
  | zero => simp [tryLoop_zero]
  | succ T ih =>
    rw [tryLoop_succ, tryStep_apply, ih, pow_succ]
    simp [mul_comm]

theorem tryLoop_some_le (cand : PMF α) (S : Finset α) (κ : ℝ≥0∞)
    (hκ : ∀ a ∈ S, cand a = κ) (T : ℕ) (a : α) :
    tryLoop cand S T (some a) ≤ if a ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := by
  have hsum := card_mul_add_rejMass cand S κ hκ
  induction T with
  | zero => simp [tryLoop_zero]
  | succ T ih =>
    rw [tryLoop_succ, tryStep_apply]
    have hfirst : (∑' c, if c ∈ S then cand c * (PMF.pure (some c) : PMF (Option α)) (some a)
        else 0) = if a ∈ S then κ else 0 := by
      rw [tsum_eq_single a]
      · by_cases ha : a ∈ S <;> simp [ha, hκ]
      · intro c hc
        split_ifs <;> simp [PMF.pure_apply, Ne.symm hc]
    rw [hfirst]
    by_cases ha : a ∈ S
    · simp only [if_pos ha] at ih ⊢
      have hne : (S.card : ℝ≥0∞) ≠ 0 := by
        simp only [ne_eq, Nat.cast_eq_zero, Finset.card_eq_zero]
        exact Finset.ne_empty_of_mem ha
      have hρ : rejMass cand S = 1 - (S.card : ℝ≥0∞) * κ :=
        ENNReal.eq_sub_of_add_eq (by
          intro htop
          have : (S.card : ℝ≥0∞) * κ ≤ 1 := hsum ▸ le_self_add
          rw [htop] at this; exact absurd this (by simp)) (by rw [add_comm]; exact hsum)
      have hκle : κ ≤ (S.card : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.le_inv_iff_mul_le, mul_comm]
        exact hsum ▸ le_self_add
      calc κ + rejMass cand S * tryLoop cand S T (some a)
          ≤ κ + (1 - (S.card : ℝ≥0∞) * κ) * (S.card : ℝ≥0∞)⁻¹ := by rw [hρ]; gcongr
        _ = κ + ((S.card : ℝ≥0∞)⁻¹ - κ) := by
            rw [ENNReal.sub_mul (fun _ _ => ENNReal.inv_ne_top.mpr hne), one_mul,
              mul_comm (S.card : ℝ≥0∞) κ, mul_assoc,
              ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _), mul_one]
        _ = (S.card : ℝ≥0∞)⁻¹ := add_tsub_cancel_of_le hκle
    · simp only [if_neg ha] at ih ⊢
      simp only [nonpos_iff_eq_zero] at ih
      simp [ih]

/-- **A rejection loop is dominated by the uniform law on its targets**, with defect
`(1 − |S| κ)^T` (at `none`), when each target has candidate probability `κ`. -/
theorem tryLoop_dominated (cand : PMF α) (S : Finset α) (hS : S.Nonempty) (κ : ℝ≥0∞)
    (hκ : ∀ a ∈ S, cand a = κ) (T : ℕ) {δ : ℝ}
    (hδ : (1 - (S.card : ℝ≥0∞) * κ) ^ T ≤ ENNReal.ofReal δ) :
    Dominated (tryLoop cand S T)
      ((Cslib.Probability.PMF.uniformOfFinset S hS).map some) 1 δ := by
  have hsum := card_mul_add_rejMass cand S κ hκ
  have hρ : rejMass cand S = 1 - (S.card : ℝ≥0∞) * κ :=
    ENNReal.eq_sub_of_add_eq (by
      intro htop
      have : (S.card : ℝ≥0∞) * κ ≤ 1 := hsum ▸ le_self_add
      rw [htop] at this; exact absurd this (by simp)) (by rw [add_comm]; exact hsum)
  refine ⟨fun z => if z = none then rejMass cand S ^ T else 0, fun z => ?_, ?_⟩
  · rw [ENNReal.ofReal_one, one_mul]
    cases z with
    | none => simp [tryLoop_none]
    | some a =>
      refine (tryLoop_some_le cand S κ hκ T a).trans (le_of_eq ?_)
      rw [PMF.map_apply, tsum_eq_single a (fun b hb => by simp [Ne.symm hb]),
        Cslib.Probability.PMF.uniformOfFinset_apply]
      simp
  · rw [tsum_eq_single none (fun b hb => by simp [hb])]
    simp only [if_true]
    rw [hρ]; exact hδ

end Loop

/-! ### Domination under `map` and `bind` -/

/-- Domination (with `c = 1`) is preserved by `map`. -/
theorem dominated_map {α β : Type} {μ ν : PMF α} {δ : ℝ} (h : Dominated μ ν 1 δ) (f : α → β) :
    Dominated (μ.map f) (ν.map f) 1 δ := by
  classical
  obtain ⟨e, he, hδ⟩ := h
  refine ⟨fun b => ∑' a, if b = f a then e a else 0, fun b => ?_, ?_⟩
  · rw [ENNReal.ofReal_one, one_mul, PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun a => ?_
    split_ifs
    · simpa using he a
    · simp
  · rw [ENNReal.tsum_comm]
    refine le_trans (le_of_eq ?_) hδ
    exact tsum_congr fun a => by rw [tsum_ite_eq]

/-- Domination (with `c = 1`) is preserved by `bind`, adding the defects; the kernels need to be
dominated only on the support of the dominating law. -/
theorem dominated_bind {α β : Type} {μ ν : PMF α} {κ κ' : α → PMF β} {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁)
    (hδ₂ : 0 ≤ δ₂) (h : Dominated μ ν 1 δ₁) (hk : ∀ a ∈ ν.support, Dominated (κ a) (κ' a) 1 δ₂) :
    Dominated (μ.bind κ) (ν.bind κ') 1 (δ₁ + δ₂) := by
  classical
  obtain ⟨e, he, hδ⟩ := h
  let e' : α → β → ℝ≥0∞ := fun a => if ha : a ∈ ν.support then (hk a ha).choose else 0
  have he' : ∀ a (ha : a ∈ ν.support), e' a = (hk a ha).choose := fun a ha => dif_pos ha
  have he'1 : ∀ a ∈ ν.support, ∀ b, κ a b ≤ κ' a b + e' a b := fun a ha b => by
    have h1 : ENNReal.ofReal 1 * κ' a b = κ' a b := by rw [ENNReal.ofReal_one, one_mul]
    rw [he' a ha]
    exact ((hk a ha).choose_spec.1 b).trans (add_le_add_left (le_of_eq h1) _)
  have he'2 : ∀ a ∈ ν.support, ∑' b, e' a b ≤ ENNReal.ofReal δ₂ := fun a ha => by
    rw [he' a ha]; exact (hk a ha).choose_spec.2
  refine ⟨fun b => ∑' a, ν a * e' a b + ∑' a, e a * κ a b, fun b => ?_, ?_⟩
  · rw [ENNReal.ofReal_one, one_mul, PMF.bind_apply, PMF.bind_apply]
    calc ∑' a, μ a * κ a b ≤ ∑' a, (ν a * κ' a b + ν a * e' a b + e a * κ a b) := by
          refine ENNReal.tsum_le_tsum fun a => ?_
          have h1 : μ a * κ a b ≤ ν a * κ a b + e a * κ a b := by
            rw [← add_mul]; gcongr; simpa using he a
          refine h1.trans ?_
          gcongr
          by_cases ha : a ∈ ν.support
          · rw [← mul_add]; gcongr; exact he'1 a ha b
          · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
      _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_add, add_assoc]
  · rw [ENNReal.tsum_add, ENNReal.ofReal_add hδ₁ hδ₂, add_comm (ENNReal.ofReal δ₁)]
    gcongr
    · rw [ENNReal.tsum_comm]
      calc ∑' a, ∑' b, ν a * e' a b = ∑' a, ν a * ∑' b, e' a b :=
            tsum_congr fun a => ENNReal.tsum_mul_left
        _ ≤ ∑' a, ν a * ENNReal.ofReal δ₂ := by
            refine ENNReal.tsum_le_tsum fun a => ?_
            by_cases ha : a ∈ ν.support
            · gcongr; exact he'2 a ha
            · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
        _ = ENNReal.ofReal δ₂ := by rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
    · rw [ENNReal.tsum_comm]
      calc ∑' a, ∑' b, e a * κ a b = ∑' a, e a * ∑' b, κ a b :=
            tsum_congr fun a => ENNReal.tsum_mul_left
        _ = ∑' a, e a := by simp [(κ _).tsum_coe]
        _ ≤ _ := hδ

/-- Domination is monotone in the defect. -/
theorem Dominated.mono {α : Type} {μ ν : PMF α} {c δ δ' : ℝ} (h : Dominated μ ν c δ)
    (hle : δ ≤ δ') : Dominated μ ν c δ' := by
  obtain ⟨e, he, hδ⟩ := h
  exact ⟨e, he, hδ.trans (ENNReal.ofReal_le_ofReal hle)⟩

/-- A defect bound in closed form: `(1 − k/M)^T ≤ r^T` once `1 − k/M ≤ r`. -/
theorem pow_defect_le (k M : ℕ) (hM : 0 < M) (r : ℝ) (hr : 0 ≤ r) (h : 1 - (k : ℝ) / M ≤ r)
    (T : ℕ) :
    (1 - (k : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹) ^ T ≤ ENNReal.ofReal (r ^ T) := by
  rw [ENNReal.ofReal_pow hr]
  gcongr
  rw [tsub_le_iff_right]
  have hk : (k : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((k : ℝ) / M) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hM), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, div_eq_mul_inv]
  rw [hk, ← ENNReal.ofReal_add hr (by positivity), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### The ideal RSA sampler -/

/-- An `ℓ`-bit candidate: `2^{ℓ−1} + c`, `c` uniform below `2^{ℓ−1}` (`ℓ − 1` fair coins under a
set top bit). -/
noncomputable def primeCand (ℓ : ℕ) : PMF ℕ :=
  (uniformBelow (2 ^ (ℓ - 1))).map fun c => 2 ^ (ℓ - 1) + c

/-- The loop for `p`: a good prime by rejection, `T` tries. -/
noncomputable def pLoop (rp : RSA.Params) (T : ℕ) : PMF (Option ℕ) :=
  tryLoop (primeCand rp.primeBits) (goodPrimes rp.primeBits rp.e) T

/-- The loop for `q`: a good prime other than `p` by rejection, `T` tries. -/
noncomputable def qLoop (rp : RSA.Params) (p T : ℕ) : PMF (Option ℕ) :=
  tryLoop (primeCand rp.primeBits) ((goodPrimes rp.primeBits rp.e).erase p) T

/-- The law of `(p, q)`: the two loops, and the fixed key `fb` if one of them is exhausted. -/
noncomputable def pairSampler (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ) : PMF (ℕ × ℕ) :=
  (pLoop rp T).bind fun op =>
    op.elim (PMF.pure fb) fun p => (qLoop rp p T).map fun oq => oq.elim fb fun q => (p, q)

/-- The loop for `x`: a `2ℓ`-bit word below `n` by rejection, `T` tries. -/
noncomputable def xLoop (rp : RSA.Params) (n T : ℕ) : PMF (Option ℕ) :=
  tryLoop (uniformBelow (2 ^ (2 * rp.primeBits))) (Finset.range n) T

/-- What the inverter's success depends on, `(pk, y, x)`, for the modulus `n` and the preimage
`x`. -/
def triple (rp : RSA.Params) (n x : ℕ) : List Bool × List Bool × List Bool :=
  (natWord (2 * rp.primeBits) n, natWord (2 * rp.primeBits) (x ^ rp.e % n),
    natWord (2 * rp.primeBits) x)

/-- **The law of `(pk, y, x)` of the rejection sampler** with `T` tries per loop and fallback key
`fb` (`x = 0` if the `x`-loop is exhausted). -/
noncomputable def idealTriples (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ) :
    PMF (List Bool × List Bool × List Bool) :=
  (pairSampler rp T fb).bind fun pq =>
    (xLoop rp (modOf pq) T).map fun ox => triple rp (modOf pq) (ox.getD 0)

/-! ### Its domination by `RSAGen` -/

theorem uniformBelow_apply_of_lt {N a : ℕ} (h : a < N) : uniformBelow N a = (N : ℝ≥0∞)⁻¹ := by
  rw [uniformBelow, Cslib.Probability.PMF.uniformOfFinset_apply, if_pos (by simp; omega)]
  simp [max_eq_left (show 1 ≤ N by omega)]

theorem uniformBelow_eq {n : ℕ} (hn : 1 ≤ n) :
    uniformBelow n = Cslib.Probability.PMF.uniformOfFinset (Finset.range n)
      (Finset.nonempty_range_iff.mpr (by omega)) := by
  ext a
  rw [uniformBelow, Cslib.Probability.PMF.uniformOfFinset_apply,
    Cslib.Probability.PMF.uniformOfFinset_apply, max_eq_left hn]

theorem mem_goodPrimes {ℓ e a : ℕ} (ha : a ∈ goodPrimes ℓ e) : 2 ^ (ℓ - 1) ≤ a ∧ a < 2 ^ ℓ := by
  unfold goodPrimes at ha
  simpa using (Finset.mem_filter.mp ha).1

theorem two_pow_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  simp [pow_succ, mul_comm]

theorem primeCand_apply {ℓ a : ℕ} (hℓ : 1 ≤ ℓ) (h1 : 2 ^ (ℓ - 1) ≤ a) (h2 : a < 2 ^ ℓ) :
    primeCand ℓ a = ((2 ^ (ℓ - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  have h2' := two_pow_eq hℓ
  rw [primeCand, PMF.map_apply, tsum_eq_single (a - 2 ^ (ℓ - 1)) (fun c hc => by
    rw [if_neg (by omega)])]
  rw [if_pos (by omega), uniformBelow_apply_of_lt (by omega)]

theorem two_le_card_goodPrimes {ℓ e : ℕ} (h : (primePairs ℓ e).Nonempty) :
    2 ≤ (goodPrimes ℓ e).card := by
  obtain ⟨⟨p, q⟩, hpq⟩ := h
  simp only [primePairs, Finset.mem_filter, Finset.mem_product] at hpq
  have hsub : ({p, q} : Finset ℕ) ⊆ goodPrimes ℓ e := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hpq.1.1
    · exact hpq.1.2
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hpq.2] at this

theorem erase_nonempty {ℓ e : ℕ} (h : (primePairs ℓ e).Nonempty) (p : ℕ) :
    ((goodPrimes ℓ e).erase p).Nonempty := by
  have h2 := two_le_card_goodPrimes h
  have := Finset.pred_card_le_card_erase (s := goodPrimes ℓ e) (a := p)
  exact Finset.card_pos.mp (by omega)

theorem goodPrimes_nonempty {ℓ e : ℕ} (h : (primePairs ℓ e).Nonempty) :
    (goodPrimes ℓ e).Nonempty :=
  Finset.card_pos.mp (by have := two_le_card_goodPrimes h; omega)

theorem primePairs_eq_offDiag (ℓ e : ℕ) : primePairs ℓ e = (goodPrimes ℓ e).offDiag := by
  ext ⟨a, b⟩
  simp [primePairs, Finset.mem_offDiag, and_assoc]

/-- **`RSAGen`'s pair law, sequentially**: `p` uniform among the good primes, then `q` uniform
among the others. -/
theorem modLaw_eq_bind (rp : RSA.Params) (h : (primePairs rp.primeBits rp.e).Nonempty) :
    modLaw rp h =
      (Cslib.Probability.PMF.uniformOfFinset _ (goodPrimes_nonempty h)).bind fun p =>
        (Cslib.Probability.PMF.uniformOfFinset _ (erase_nonempty h p)).map (Prod.mk p) := by
  set S := goodPrimes rp.primeBits rp.e with hS
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b (fun c hc => by simp [Ne.symm hc])]
    simp only [if_true, modLaw, Cslib.Probability.PMF.uniformOfFinset_apply]
    rw [primePairs_eq_offDiag, Finset.offDiag_card]
    simp only [Finset.mem_offDiag]
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S.erase a
      · have hb' := Finset.mem_erase.mp hb
        rw [if_pos ⟨ha, hb'.2, Ne.symm hb'.1⟩, if_pos ha, if_pos hb, Finset.card_erase_of_mem ha]
        have hg : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, ha⟩
        rw [show S.card * S.card - S.card = S.card * (S.card - 1) by
          rw [Nat.mul_sub, mul_one], Nat.cast_mul,
          ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
      · rw [if_neg (fun hh => hb (Finset.mem_erase.mpr ⟨Ne.symm hh.2.2, hh.2.1⟩)), if_neg hb,
          mul_zero]
    · rw [if_neg (fun hh => ha hh.1), if_neg ha, zero_mul]
  · intro p hp
    rw [PMF.map_apply]
    simp [Ne.symm hp]

theorem card_goodPrimes_le_nat (rp : RSA.Params) (hℓ : 1 ≤ rp.primeBits) :
    (goodPrimes rp.primeBits rp.e).card ≤ 2 ^ (rp.primeBits - 1) := by
  have := card_goodPrimes_le rp hℓ
  exact_mod_cast this

/-- The common closed form of the two prime-loop defects. -/
noncomputable def primeRate (rp : RSA.Params) : ℝ :=
  1 - (((goodPrimes rp.primeBits rp.e).card : ℝ) - 1) / 2 ^ (rp.primeBits - 1)

theorem primeRate_nonneg (rp : RSA.Params) (hℓ : 1 ≤ rp.primeBits) : 0 ≤ primeRate rp := by
  have hg := card_goodPrimes_le rp hℓ
  have hM : (0 : ℝ) < 2 ^ (rp.primeBits - 1) := by positivity
  have : (((goodPrimes rp.primeBits rp.e).card : ℝ) - 1) / 2 ^ (rp.primeBits - 1) ≤ 1 := by
    rw [div_le_one hM]; linarith
  unfold primeRate; linarith

/-- **The pair sampler is dominated by `RSAGen`'s pair law**, with defect `2 (1 − (g − 1)/2^{ℓ−1})^T`. -/
theorem pairSampler_dominated (rp : RSA.Params) (h : (primePairs rp.primeBits rp.e).Nonempty)
    (hℓ : 1 ≤ rp.primeBits) (T : ℕ) (fb : ℕ × ℕ) :
    Dominated (pairSampler rp T fb) (modLaw rp h) 1 (primeRate rp ^ T + primeRate rp ^ T) := by
  set S := goodPrimes rp.primeBits rp.e with hS
  set M : ℕ := 2 ^ (rp.primeBits - 1) with hMdef
  have hM : 0 < M := by positivity
  have hMr : ((M : ℕ) : ℝ) = 2 ^ (rp.primeBits - 1) := by simp [hMdef]
  have hgM := card_goodPrimes_le_nat rp hℓ
  have hg2 := two_le_card_goodPrimes h
  have hr := primeRate_nonneg rp hℓ
  have hκ : ∀ T' : Finset ℕ, T' ⊆ S → ∀ a ∈ T', primeCand rp.primeBits a = (M : ℝ≥0∞)⁻¹ :=
    fun T' hT a ha => by
      have := mem_goodPrimes (hT ha)
      exact primeCand_apply hℓ this.1 this.2
  -- the `p`-loop
  have hp : Dominated (pLoop rp T)
      ((Cslib.Probability.PMF.uniformOfFinset S (goodPrimes_nonempty h)).map some) 1
      (primeRate rp ^ T) := by
    refine tryLoop_dominated _ S _ _ (hκ S le_rfl) T ?_
    refine pow_defect_le _ M hM _ hr ?_ T
    rw [primeRate, hMr]
    have : (0 : ℝ) < 2 ^ (rp.primeBits - 1) := by positivity
    have h1 : ((S.card : ℝ) - 1) / 2 ^ (rp.primeBits - 1) ≤ (S.card : ℝ) / 2 ^ (rp.primeBits - 1) :=
      div_le_div_of_nonneg_right (by linarith) this.le
    linarith
  -- the `q`-loop, for each good `p`
  have hq : ∀ p ∈ S, Dominated (qLoop rp p T)
      ((Cslib.Probability.PMF.uniformOfFinset (S.erase p) (erase_nonempty h p)).map some) 1
      (primeRate rp ^ T) := fun p hpS => by
    refine tryLoop_dominated _ (S.erase p) _ _ (hκ _ (Finset.erase_subset _ _)) T ?_
    refine pow_defect_le _ M hM _ hr ?_ T
    rw [primeRate, hMr, Finset.card_erase_of_mem hpS, Nat.cast_sub (show 1 ≤ S.card by rw [hS]; omega),
      Nat.cast_one]
  have key := dominated_bind (κ := fun op : Option ℕ => op.elim (PMF.pure fb) fun p =>
      (qLoop rp p T).map fun oq => oq.elim fb fun q => (p, q))
    (κ' := fun op : Option ℕ => op.elim (PMF.pure fb) fun p =>
      (Cslib.Probability.PMF.uniformOfFinset (S.erase p) (erase_nonempty h p)).map (Prod.mk p))
    (pow_nonneg hr T) (pow_nonneg hr T) hp (fun op hop => by
      rw [PMF.support_map] at hop
      obtain ⟨p, hpS, rfl⟩ := hop
      rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hpS
      have := dominated_map (hq p hpS) (fun oq => oq.elim fb fun q => (p, q))
      rwa [PMF.map_comp] at this)
  rw [PMF.bind_map] at key
  rw [modLaw_eq_bind rp h]
  exact key

/-- **The ideal sampler is dominated by `RSAGen`** with `c = 1` and defect `rsaFail`: the
probabilistic content of `Foundations.RSATDF.machines_exist`. -/
theorem idealTriples_dominated (rp : RSA.Params) (h : (primePairs rp.primeBits rp.e).Nonempty)
    (hℓ : 1 ≤ rp.primeBits) (T : ℕ) (fb : ℕ × ℕ) :
    Dominated (idealTriples rp T fb) (rsaTriples rp h) 1 (rsaFail rp T) := by
  have hr := primeRate_nonneg rp hℓ
  set N : ℕ := 2 ^ (2 * rp.primeBits) with hNdef
  have hN : 0 < N := by positivity
  have key := dominated_bind
    (κ' := fun pq : ℕ × ℕ => (uniformBelow (modOf pq)).map (triple rp (modOf pq)))
    (add_nonneg (pow_nonneg hr T) (pow_nonneg hr T)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) T)
    (pairSampler_dominated rp h hℓ T fb) (fun pq hpq => by
      rw [modLaw, Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hpq
      simp only [primePairs, Finset.mem_filter, Finset.mem_product] at hpq
      have hp := mem_goodPrimes hpq.1.1
      have hq := mem_goodPrimes hpq.1.2
      set n := modOf pq with hn
      have h2 := two_pow_eq hℓ
      have hlo : 2 ^ (rp.primeBits - 1) * 2 ^ (rp.primeBits - 1) ≤ n :=
        Nat.mul_le_mul hp.1 hq.1
      have hhi : n < N := by
        rw [hNdef, pow_mul', sq, hn, modOf]
        exact Nat.mul_lt_mul'' hp.2 hq.2
      have hN4 : N = 4 * (2 ^ (rp.primeBits - 1) * 2 ^ (rp.primeBits - 1)) := by
        rw [hNdef, pow_mul', sq, h2]; ring
      have hn1 : 1 ≤ n := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hlo
      have hx := tryLoop_dominated (uniformBelow N) (Finset.range n)
        ⟨0, Finset.mem_range.mpr (by omega)⟩ (N : ℝ≥0∞)⁻¹
        (fun a ha => uniformBelow_apply_of_lt (by simp at ha; omega)) T
        (δ := (3 / 4 : ℝ) ^ T) (by
          refine pow_defect_le _ N hN _ (by norm_num) ?_ T
          rw [Finset.card_range]
          have hNr : (0 : ℝ) < N := by exact_mod_cast hN
          rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hNr]
          have : (N : ℝ) ≤ 4 * n := by exact_mod_cast (hN4 ▸ Nat.mul_le_mul_left 4 hlo)
          linarith)
      have := dominated_map hx fun ox => triple rp n (ox.getD 0)
      rw [PMF.map_comp, ← uniformBelow_eq hn1] at this
      exact this)
  refine Dominated.mono key (le_of_eq ?_)
  rw [rsaFail, primeRate]; ring

/-! ### The primality obligation: Miller–Rabin with hard-wired bases -/

/-- `s` in `n − 1 = 2^s d`, `d` odd. -/
def mrS (n : ℕ) : ℕ := (n - 1).factorization 2

/-- `d` in `n − 1 = 2^s d`, `d` odd. -/
def mrD (n : ℕ) : ℕ := (n - 1) / 2 ^ mrS n

theorem two_pow_mrS_mul_mrD (n : ℕ) : 2 ^ mrS n * mrD n = n - 1 :=
  Nat.ordProj_mul_ordCompl_eq_self (n - 1) 2

/-- **`a` is a strong liar for `n`** (Miller–Rabin): `a^d ≡ 1` or `a^{2^i d} ≡ −1 (mod n)` for some
`i < s`. For odd composite `n`, every `a` that is not a liar is a witness of compositeness. -/
def MRLiar (n a : ℕ) : Prop :=
  a ^ mrD n % n = 1 ∨ ∃ i, i < mrS n ∧ a ^ (2 ^ i * mrD n) % n = n - 1

instance (n a : ℕ) : Decidable (MRLiar n a) := by unfold MRLiar; infer_instance

/-- **A prime has no witness**: every `a` not divisible by an odd prime `p` is a strong liar for
`p`. So a Miller–Rabin test with any bases accepts every prime. -/
theorem mrLiar_of_prime {p a : ℕ} (hp : p.Prime) (hodd : p % 2 = 1) (ha : ¬ p ∣ a) :
    MRLiar p a := by
  haveI hfact : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by
    rcases hp.eq_two_or_odd' with h | h
    · subst h; simp at hodd
    · have := hp.two_le; omega
  obtain ⟨x, hx⟩ : ∃ x : ZMod p, x = (a : ZMod p) ^ mrD p := ⟨_, rfl⟩
  have hval : ∀ m : ℕ, ((a : ZMod p) ^ m = 1 ↔ a ^ m % p = 1) ∧
      ((a : ZMod p) ^ m = -1 ↔ a ^ m % p = p - 1) := fun m => by
    have hv : ((a ^ m : ℕ) : ZMod p).val = a ^ m % p := ZMod.val_natCast _ _
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    constructor
    · rw [← Nat.cast_pow, ← hv]
      constructor
      · intro h; rw [h, ZMod.val_one]
      · intro h; exact (ZMod.val_injective _) (by rw [h, ZMod.val_one])
    · rw [← Nat.cast_pow, ← hv, Nat.add_sub_cancel]
      constructor
      · intro h; rw [h, ZMod.val_neg_one]
      · intro h; exact (ZMod.val_injective _) (by rw [h, ZMod.val_neg_one])
  have hunit : (a : ZMod p) ≠ 0 := by
    rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  have hferm : x ^ 2 ^ mrS p = 1 := by
    rw [hx, ← pow_mul, mul_comm, two_pow_mrS_mul_mrD]
    exact ZMod.pow_card_sub_one_eq_one hunit
  by_cases h0 : x = 1
  · left; exact ((hval _).1).mp (hx ▸ h0)
  right
  have hex : ∃ i, x ^ 2 ^ (i + 1) = 1 := by
    have hs : 1 ≤ mrS p := by
      by_contra hs
      have : mrS p = 0 := by omega
      rw [this, pow_zero, pow_one] at hferm
      exact h0 hferm
    exact ⟨mrS p - 1, by rw [Nat.sub_add_cancel hs]; exact hferm⟩
  classical
  let i := Nat.find hex
  have hi : x ^ 2 ^ (i + 1) = 1 := Nat.find_spec hex
  have hne : x ^ 2 ^ i ≠ 1 := by
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · rw [hi0, pow_zero, pow_one]; exact h0
    · have := Nat.find_min hex (show i - 1 < i by omega)
      rwa [Nat.sub_add_cancel hi0] at this
  have hsq : x ^ 2 ^ i * x ^ 2 ^ i = 1 := by
    rw [← pow_add, ← two_mul, ← pow_succ']; exact hi
  have hneg : x ^ 2 ^ i = -1 := (mul_self_eq_one_iff.mp hsq).resolve_left hne
  have hlt : i < mrS p := by
    by_contra hge
    rw [not_lt] at hge
    have : x ^ 2 ^ mrS p * x ^ 2 ^ mrS p = 1 → False := fun _ => by
      have hpow : x ^ 2 ^ i = (x ^ 2 ^ mrS p) ^ 2 ^ (i - mrS p) := by
        rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hge]
      rw [hpow, hferm, one_pow] at hneg
      have : (1 : ZMod p) ≠ -1 := by
        intro h
        have h2 : (2 : ZMod p) = 0 := by
          calc (2 : ZMod p) = 1 + 1 := by norm_num
            _ = 1 + -1 := by rw [← h]
            _ = 0 := by ring
        have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
        rw [ZMod.natCast_eq_zero_iff] at this
        have := Nat.le_of_dvd (by norm_num) this
        omega
      exact this hneg
    exact this (by rw [hferm, one_mul])
  refine ⟨i, hlt, ((hval _).2).mp ?_⟩
  rw [mul_comm, pow_mul, ← hx, hneg]

/-- **Rabin's bound, weakened to `1/2`**: an odd composite `n` has at most `(n − 1)/2` strong liars
in `[0, n)` (they lie in a proper subgroup of `(Z/n)^*`). -/
def MRLiarsHalf : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → ¬ n.Prime →
    2 * ((Finset.range n).filter (MRLiar n)).card ≤ n - 1

/-- `B` contains a Miller–Rabin witness for every odd composite below `2^ℓ`. -/
def MRBases (ℓ : ℕ) (B : Finset ℕ) : Prop :=
  ∀ n : ℕ, n < 2 ^ ℓ → 1 < n → n % 2 = 1 → ¬ n.Prime → ∃ a ∈ B, ¬ MRLiar n a

/-- For every `ℓ`, a set of at most `3ℓ` bases below `2^{2ℓ}` with a witness for every odd composite
below `2^ℓ` (a consequence of `MRLiarsHalf` by counting: a base drawn below `2^{2ℓ}` is a liar for a
fixed odd composite with probability at most `3/4`, and `2^ℓ (3/4)^{3ℓ} < 1`). -/
def MRBasesExist : Prop :=
  ∀ ℓ : ℕ, ∃ B : Finset ℕ, B.card ≤ 3 * ℓ ∧ (∀ a ∈ B, a < 2 ^ (2 * ℓ)) ∧ MRBases ℓ B

open SigabaNeo.Tape SigabaNeo.Lattices.Algo in
/-- **An exact primality test as a tape program, polynomial in `ℓ`**: for every `ℓ`, a coin-free
program on at most `C` tapes that, started with `m < 2^ℓ` in `ℓ` bits (`toBits`, little-endian) on
tape `i₀` and blank tapes elsewhere, leaves `[decide (m prime)]` on tape `o`, with time bound,
length bound and size at most `C (ℓ + 1)^d`. The program may depend on `ℓ` (hard-wired bases). -/
def PrimalityProg : Prop :=
  ∃ C d : ℕ, ∀ ℓ : ℕ, ∃ (k : ℕ) (P : Prog k) (i₀ o : Fin k), k ≤ C ∧ P.WF ∧ P.CoinFree ∧
    (∀ m, m < 2 ^ ℓ → Prog.run P (inputStore i₀ (toBits ℓ m)) o = [decide (Nat.Prime m)]) ∧
    Prog.timeBound P ℓ + Prog.lenBound P ℓ + P.size ≤ C * (ℓ + 1) ^ d

end RSATDF

end Foundations
