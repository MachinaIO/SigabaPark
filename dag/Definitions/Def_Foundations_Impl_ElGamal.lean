import Definitions.Def_Foundations_PKE
import Definitions.Def_Foundations_KDF
import Definitions.Def_Foundations_Impl_DH
import Definitions.Def_Foundations_Impl_StreamCipher

/-!
# ElGamal encryption without random oracles: Theorem 11.5 (DDH + secure KDF + semantic security)

Boneh–Shoup (v0.6), Section 11.5 (p. 445): the ElGamal scheme `E_EG = (G, E, D)` over a cyclic
group `G = ⟨g⟩` of prime order `q`, a symmetric cipher `E_s = (E_s, D_s)` over `(K, M, C)` and a hash
function `H : G² → K`:

  `G() := α ←R Z_q, u ← g^α; output (pk = u, sk = α)`,
  `E(u, m) := β ←R Z_q, v ← g^β, w ← u^β, k ← H(v, w), c ← E_s(k, m); output (v, c)`,
  `D(α, (v, c)) := w ← v^α, k ← H(v, w); output D_s(k, c)`.

Theorem 11.5 (p. 449; Section 11.5.2, p. 448–451): if DDH holds in `G`, `H` is a secure KDF
(Attack Game 11.3, Definition 11.5, p. 448–449) and `E_s` is semantically secure, then `E_EG` is
semantically secure, with `SSadv[A, E_EG] ≤ 2 DDHadv[B_ddh] + 2 KDFadv[B_kdf] + SSadv[B_s, E_s]`
(11.14).

This file proves the theorem for the primitive `PKESemSec p` (`Def_Foundations_PKE`), over the
order-`q` subgroup of `Z_p^*` (`DLog.ZpParams`, `Def_Foundations_DLog_Group`), with the DDH
assumption `DLog.ddh` as the only premise, **for every implementation with the ElGamal laws** built
on **any** KDF implementation (`Foundations.KDF`, `Def_Foundations_KDF`) and **any** cipher
implementation (`Foundations.Cipher`, `Def_Foundations_Cipher`; e.g. the one-time pad of
`Def_Foundations_Impl_OTP`, for which the cipher term vanishes). The construction's machines and
the reduction machines are interfaces here (`Laws`, `DDHLaw`, `KDFLaw`, `SSLaw`); their existence
with polynomial cost is stated as the theorem nodes `Foundations.ElGamal.machines_exist` and
`Foundations.ElGamal.reductions_exist`.

## Spaces and parameters

* `G` is the set of encodings `groupSet P = {P.elt α : α ∈ Z_q}` (`w = ⌊log₂ p⌋ + 1` bits each).
* The KDF is `H : G × G → {0,1}^ℓ` at `λ_K` bits: `kdfParams P λ_K ℓ` (`X = Y = G`, sampled
  uniformly by the KDF challenger). In a valid group `α ↦ g^α` is injective on `Z_q` (`elt_injOn`,
  via the order of `g` in `ZMod p`), so the uniform law on `G` is the image of the uniform exponent
  (`uniformOfFinset_groupSet`).
* The cipher has keys `K = {0,1}^ℓ` and the message space of the scheme: `cipherParams λ_s ℓ
  msgLens`, at `λ_s` bits.
* Ciphertexts are `encodeTuple [g^β, c]`; the secret key is `st α`, an encoding of the
  implementation's choice.

## The laws of an implementation (`Laws P p pK h pC e impl D st`)

`G` outputs `(g^α, st α)` for `α ← D`; `E(g^α, m)` draws `β ← D`, `k ← H(g^β, g^{αβ mod q})`,
`c ← E_s(k, m)` and outputs `encodeTuple [g^β, c]`; `D` decrypts honest ciphertexts with the same
key. The exponent sampler `D` is the implementation's: a clocked fair-coin machine cannot sample
`Z_q` exactly, so with `D = NumberKit.expSampler q t` (`t` coins, reduce mod `q`) the law is only
`c₀ = 1 + q/2^t` times uniform, pointwise (`NumberKit.expSampler_le`).

## The proof

The hybrids (`hyb0`, `hyb1`, `hyb2`), each a law over the adversary's output with the challenger
`hybOracle b v k` (answer `(v, E_s(k, m_b))` to the first well-formed query):

| step | from | to | cost |
| --- | --- | --- | --- |
| `ssExp_eq_hyb0` | Experiment `b` | Game 0, `α, β ← D`, `k ← H(g^β, g^{αβ})` | equality (`OneShot.bind_runWith_factor`) |
| `step0` | `α, β ← D` | `α, β ←R Z_q` | `2 (c₀ − 1)` |
| `ddhReal_accept`, `ddhIdeal_accept` | Game 0 (uniform) | Game 1: `w = g^γ`, `γ ←R Z_q` | `DDHadv[B_ddh,b]` |
| `step1` | `α ←R Z_q` | `α ← D` | `c₀ − 1` |
| `kdfReal_eq`, `kdfIdeal_eq` | Game 1 | Game 2: `k ←R {0,1}^ℓ`, `β ←R Z_q` | `KDFadv[B_kdf,b]` |
| `step2` | `β ←R Z_q` | `β ← D` | `c₀ − 1` |
| `ssExp_cipher_eq` | Game 2, `b = 0` vs `b = 1` | | `SSadv[B_s, E_s]` |

The statistical steps use `close_of_le`: if `μ ≤ c · ν` pointwise (`c ≥ 1`), every event after a
common kernel has probabilities within `c − 1` (applied to the event and its complement). With
wrappers for a fixed bit `b` (as in `Def_Foundations_Impl_StreamCipher`; the book's single wrapper
guesses `b`), `advantage_le`:

  `|SSadv[A, E_EG]| ≤ Σ_b |DDHadv[B_ddh,b]| + Σ_b |KDFadv[B_kdf,b]| + |SSadv[B_s, E_s]| + 8 (c₀ − 1)`.

**Combining the bits.** The advantages add, but the security notions bound their *squares*
(`IndistBits`: `2^λ · adv² ≤ cost`). With `(x₁ + ⋯ + x₆)² ≤ 6 (x₁² + ⋯ + x₆²)` (`sq_sum_six_le`)
and `xᵢ² ≤ cost A · Fᵢ / 2^{kᵢ}` for wrappers of cost at most `Fᵢ · cost A`,
`semanticallySecure_of_reduction` gives `λ` bits whenever

  `6 · 2^λ · (2 F₁ / 2^k + 2 F₂ / 2^{λ_K} + F₃ / 2^{λ_s} + (8 (c₀ − 1))²) ≤ 1`,

where `k` is the strength of DDH at `P`. With `expSampler q t` (`8 (c₀ − 1) = 8q/2^t`), this holds
(`hpar_of_bits`) as soon as `2^(λ+6) F₁ ≤ 2^k`, `2^(λ+6) F₂ ≤ 2^{λ_K}`, `2^(λ+5) F₃ ≤ 2^{λ_s}` and
`2^(λ+11) q² ≤ 2^{2t}`, that is for

  `λ = min(k − log₂ F₁ − 6, λ_K − log₂ F₂ − 6, λ_s − log₂ F₃ − 5, 2t − 2 log₂ q − 11)`.

The square root loss of the additive combination is the factor `6` (about `2.6` bits) and the
doubling of the DDH and KDF terms (fixed-bit wrappers): each assumption loses `log₂` of its
wrapper's cost factor and a constant, and the sampler needs `t ≥ log₂ q + (λ + 11)/2` coins.
`semanticallySecure_of_perfect`: for a perfectly secure cipher (the one-time pad) the cipher term
is `0`.

**Correctness** (`correct_of_laws`): on a well-defined KDF and a correct cipher, with exponents
below `q`, `D(sk, E(pk, m)) = m` with probability `1`.

**Submissions** (`spec_of_laws`, `spec_of_laws_perfect`): `Spec (PKESemSec p) ddhRegistry` for
`submission p P impl N k`, with no premise for correctness and the premise `(ddh, P, k)` for
semantic security; the KDF's and the cipher's security are hypotheses (they are primitives, not
registered assumptions), as the PRG's security in `StreamCipher.semanticallySecure_of_reduction`.

## Modelling choices

* The reductions are interfaces: `DDHLaw` (on `g^α ‖ g^β ‖ g^γ`, `B` accepts with the probability
  that `A` outputs `1` when its key is `g^α` and its query is answered with `(g^β, E_s(k, m_b))`,
  `k ← H(g^β, g^γ)`), `KDFLaw` (on the KDF challenge `(g^β, z)`, `|z| = ℓ`, `B` draws `α ← D`
  itself), `SSLaw` (the cipher adversary draws `α, β ← D` and forwards `A`'s query). The wrappers
  sample with the same `D` as the scheme.
* The book's KDF game hands the adversary `x = v`; the public key `u = g^α` is independent of
  `(v, w)` in Game 1, so `B_kdf` samples it — with the fair-coin sampler, which is the reason for
  `step1`.
-/

namespace Foundations

open SigabaNeo Cslib
open scoped ENNReal

namespace ElGamal

open DLog NumberKit

/-! ### Generic probability lemmas -/

/-- An event and its complement have total probability `1`. -/
theorem outer_add_compl {β : Type} (ρ : PMF β) (E : Set β) :
    ρ.toOuterMeasure E + ρ.toOuterMeasure Eᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  simp only [Set.indicator_self_add_compl_apply]
  exact PMF.tsum_coe ρ

theorem outer_le_one {β : Type} (ρ : PMF β) (E : Set β) : ρ.toOuterMeasure E ≤ 1 := by
  rw [← outer_add_compl ρ E]; exact le_self_add

/-- `μ ≤ c · ν` pointwise transfers to the probability of every event after a common kernel. -/
theorem outer_bind_le {α β : Type} {μ ν : PMF α} {c : ℝ} (h : ∀ a, μ a ≤ ENNReal.ofReal c * ν a)
    (K : α → PMF β) (E : Set β) :
    (μ.bind K).toOuterMeasure E ≤ ENNReal.ofReal c * (ν.bind K).toOuterMeasure E := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [← mul_assoc]
  exact mul_le_mul' (h a) le_rfl

/-- **The statistical step.** If `μ ≤ c · ν` pointwise (`c ≥ 1`), then for every kernel `K` and
event `E`, the probabilities of `E` after `μ.bind K` and `ν.bind K` differ by at most `c − 1`. -/
theorem close_of_le {α β : Type} {μ ν : PMF α} {c : ℝ} (hc : 1 ≤ c)
    (h : ∀ a, μ a ≤ ENNReal.ofReal c * ν a) (K : α → PMF β) (E : Set β) :
    |((μ.bind K).toOuterMeasure E).toReal - ((ν.bind K).toOuterMeasure E).toReal| ≤ c - 1 := by
  have h1 := outer_bind_le h K E
  have h2 := outer_bind_le h K Eᶜ
  have s1 := outer_add_compl (μ.bind K) E
  have s2 := outer_add_compl (ν.bind K) E
  have fin : ∀ (ρ : PMF β) (F : Set β), ρ.toOuterMeasure F ≠ ⊤ := fun ρ F =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one ρ F)
  have r1 : ((μ.bind K).toOuterMeasure E).toReal ≤ c * ((ν.bind K).toOuterMeasure E).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin _ _)) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this
  have r2 : ((μ.bind K).toOuterMeasure Eᶜ).toReal ≤ c * ((ν.bind K).toOuterMeasure Eᶜ).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin _ _)) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this
  have t1 : ((μ.bind K).toOuterMeasure E).toReal + ((μ.bind K).toOuterMeasure Eᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (fin _ _) (fin _ _), s1, ENNReal.toReal_one]
  have t2 : ((ν.bind K).toOuterMeasure E).toReal + ((ν.bind K).toOuterMeasure Eᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (fin _ _) (fin _ _), s2, ENNReal.toReal_one]
  have n1 : 0 ≤ ((ν.bind K).toOuterMeasure E).toReal := ENNReal.toReal_nonneg
  have n2 : 0 ≤ ((ν.bind K).toOuterMeasure Eᶜ).toReal := ENNReal.toReal_nonneg
  rw [abs_le]
  constructor <;> nlinarith

/-- The acceptance probability of a machine on instances from `μ` is the probability of an event
after a kernel `Q`, when the machine's acceptance on each instance in the support is that
probability for `Q`. -/
theorem bind_apply_eq_outer {α β : Type} (μ : PMF α) (R : α → PMF (List Bool))
    (Q : α → PMF β) (E : Set β) (h : ∀ a ∈ μ.support, R a [true] = (Q a).toOuterMeasure E) :
    (μ.bind R) [true] = (μ.bind Q).toOuterMeasure E := by
  rw [PMF.bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff μ a).mpr ha, zero_mul, zero_mul]

/-- The uniform law on the image of an injective map is the image of the uniform law. -/
theorem uniformOfFinset_image {ι α : Type} [Fintype ι] [Nonempty ι] [DecidableEq α] (f : ι → α)
    (hf : Function.Injective f) (hs : (Finset.univ.image f).Nonempty) :
    Probability.PMF.uniformOfFinset (Finset.univ.image f) hs =
      (Probability.PMF.uniformOfFintype ι).map f := by
  classical
  ext x
  rw [Probability.PMF.uniformOfFinset_apply, PMF.map_apply,
    Finset.card_image_of_injective _ hf, Finset.card_univ]
  by_cases hx : ∃ i, f i = x
  · obtain ⟨i, rfl⟩ := hx
    rw [if_pos (Finset.mem_image_of_mem f (Finset.mem_univ i)), tsum_eq_single i]
    · simp [Probability.PMF.uniformOfFintype_apply]
    · intro j hj
      have : f i ≠ f j := fun e => hj (hf e).symm
      simp [this]
  · have hx' : x ∉ Finset.univ.image f := by simpa using hx
    rw [if_neg hx']
    refine (ENNReal.tsum_eq_zero.mpr fun j => ?_).symm
    have : x ≠ f j := fun e => hx ⟨j, e.symm⟩
    simp [this]

/-! ### The group `⟨g⟩ ⊆ Z_p^*` as a set of words -/

/-- `G`: the encodings of the elements `g^α`, `α ∈ Z_q`. -/
def groupSet (P : ZpParams) : Finset (List Bool) :=
  Finset.univ.image fun i : Fin (P.q - 1 + 1) => P.elt i.val

theorem groupSet_nonempty (P : ZpParams) : (groupSet P).Nonempty :=
  ⟨P.elt 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

theorem elt_mem_groupSet (P : ZpParams) {α : ℕ} (hα : α < P.q) : P.elt α ∈ groupSet P :=
  Finset.mem_image.mpr ⟨⟨α, by omega⟩, Finset.mem_univ _, rfl⟩

theorem bitsLE_inj {w n m : ℕ} (hn : n < 2 ^ w) (hm : m < 2 ^ w) (h : bitsLE w n = bitsLE w m) :
    n = m := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < w
  · have := congrArg (fun l => l.getD i false) h
    simpa [bitsLE, hi] using this
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num)
      (by omega))), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right
      (by norm_num) (by omega)))]

/-- In a valid group, `α ↦ enc(g^α)` is injective on `Z_q`. -/
theorem elt_injOn (P : ZpParams) (hv : P.Valid) {a b : ℕ} (ha : a < P.q) (hb : b < P.q)
    (h : P.elt a = P.elt b) : a = b := by
  obtain ⟨hp, hq, -, hgq, hg1⟩ := hv
  have hp2 := hp.two_le
  have hlt : ∀ x, powMod P.g x P.p < 2 ^ P.width := fun x => by
    rw [powMod_eq]
    exact lt_trans (Nat.mod_lt _ (by omega)) Nat.lt_log2_self
  have e := bitsLE_inj (hlt a) (hlt b) h
  rw [powMod_eq, powMod_eq] at e
  have hmod1 : 1 % P.p = 1 := Nat.mod_eq_of_lt (by omega)
  have : Fact P.q.Prime := ⟨hq⟩
  have hgq' : ((P.g : ZMod P.p)) ^ P.q = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', hmod1, hgq]
  have hg1' : ((P.g : ZMod P.p)) ≠ 1 := by
    rw [← Nat.cast_one, Ne, ZMod.natCast_eq_natCast_iff', hmod1]
    exact hg1
  have hord := orderOf_eq_prime hgq' hg1'
  have e' : ((P.g : ZMod P.p)) ^ a = (P.g : ZMod P.p) ^ b := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
    exact e
  have hfin : IsOfFinOrder ((P.g : ZMod P.p)) := isOfFinOrder_iff_pow_eq_one.mpr ⟨P.q, hq.pos, hgq'⟩
  rw [hfin.pow_inj_mod, hord, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e'
  exact e'

/-- The exponents drawn by `uniformZ q` are below `q`. -/
theorem lt_of_mem_support_uniformZ {q β : ℕ} (hq : 1 ≤ q) (hβ : β ∈ (uniformZ q).support) :
    β < q := by
  by_contra hlt
  rw [PMF.mem_support_iff, uniformZ_apply hq, if_neg hlt] at hβ
  exact hβ rfl

/-- The exponents drawn by the fair-coin sampler are below `q`. -/
theorem lt_of_mem_support_expSampler {q t β : ℕ} (hq : 1 ≤ q)
    (hβ : β ∈ (expSampler q t).support) : β < q := by
  rw [expSampler, PMF.support_map] at hβ
  obtain ⟨r, -, rfl⟩ := hβ
  exact Nat.mod_lt _ (by omega)

/-- In a valid group, the uniform law on `G` is the image of the uniform exponent. -/
theorem uniformOfFinset_groupSet (P : ZpParams) (hv : P.Valid) :
    Probability.PMF.uniformOfFinset (groupSet P) (groupSet_nonempty P) =
      (uniformZ P.q).map P.elt := by
  have hq := hv.2.1.two_le
  rw [uniformZ, PMF.map_comp]
  exact uniformOfFinset_image (fun i : Fin (P.q - 1 + 1) => P.elt i.val)
    (fun i j hij => Fin.ext (elt_injOn P hv (by omega) (by omega) hij)) _

/-! ### Parameters of the components -/

/-- The parameters of the KDF `H : G × G → {0,1}^{zLen}` at `λ_K` bits: `X = Y = G`. -/
def kdfParams (P : ZpParams) (secBits zLen : ℕ) : KDF.Params where
  secBits := secBits
  xSet := groupSet P
  ySet := groupSet P
  xSet_nonempty := groupSet_nonempty P
  ySet_nonempty := groupSet_nonempty P
  zLen := zLen

/-- The parameters of the symmetric cipher at `λ_s` bits: keys of `zLen` bits (the KDF's output),
the message space of the public-key scheme. -/
def cipherParams (secBits zLen : ℕ) (msgLens : Finset ℕ) : Cipher.Params :=
  { secBits := secBits, keyLen := zLen, msgLens := msgLens }

theorem uniformX_kdfParams (P : ZpParams) (hv : P.Valid) (secBits zLen : ℕ) :
    KDF.uniformX (kdfParams P secBits zLen) = (uniformZ P.q).map P.elt :=
  uniformOfFinset_groupSet P hv

theorem uniformY_kdfParams (P : ZpParams) (hv : P.Valid) (secBits zLen : ℕ) :
    KDF.uniformY (kdfParams P secBits zLen) = (uniformZ P.q).map P.elt :=
  uniformOfFinset_groupSet P hv

/-- On a well-defined KDF, the outputs on `X × Y` have `zLen` bits. -/
theorem length_of_mem_support_eval {pK : KDF.Params} {h : Impl KDF.sig}
    (hWD : KDF.WellDefined pK h) {x y z : List Bool} (hx : x ∈ pK.xSet) (hy : y ∈ pK.ySet)
    (hz : z ∈ (KDF.eval pK h x y).support) : z.length = pK.zLen := by
  have h1 := hWD x hx y hy
  unfold prob at h1
  have h2 : (KDF.eval pK h x y).toOuterMeasure {z | z.length = pK.zLen} = 1 := by
    rw [← ENNReal.toReal_eq_one_iff]; exact h1
  exact ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mp h2) hz

/-! ### The hybrids -/

/-- The challenger of the hybrids with the bit `b`, the group element `v` and the symmetric key
`k`: the first well-formed query `(m₀, m₁)` is answered with `(v, c)`, `c ← E_s(k, m_b)`, encoded
`encodeTuple [v, c]`; later and malformed queries get the empty word. -/
noncomputable def hybOracle (p : PKE.Params) (pC : Cipher.Params) (e : Impl Cipher.sig) (b : Bool)
    (v k : List Bool) : Fin 1 × List Bool → StateT Bool PMF (List Bool) := fun q done =>
  if done then PMF.pure ([], done) else
    match decodeArgs 2 q.2 with
    | some [m₀, m₁] =>
      if PKE.IsMsg p m₀ ∧ PKE.IsMsg p m₁ ∧ m₀.length = m₁.length then
        (Cipher.enc pC e k (if b then m₁ else m₀)).map fun c => (encodeTuple [v, c], true)
      else PMF.pure ([], done)
    | _ => PMF.pure ([], done)

/-- One run of the adversary in the hybrids: public key `u`, answer `(v, E_s(k, m_b))`. -/
noncomputable def trial (p : PKE.Params) (pC : Cipher.Params) (e : Impl Cipher.sig) (A : Machine 1)
    (b : Bool) (u v k : List Bool) : PMF (List Bool × Bool) :=
  A.runWith (hybOracle p pC e b v k) (PKE.view p u) false

/-- The event "the adversary outputs `1`". -/
def win : Set (List Bool × Bool) := {x | x.1 = [true]}

/-- **Game 0** with the exponent samplers `Dα`, `Dβ`: `u = g^α`, `v = g^β`, `k ← H(v, g^{αβ})`. -/
noncomputable def hyb0 (P : ZpParams) (p : PKE.Params) (pK : KDF.Params) (h : Impl KDF.sig)
    (pC : Cipher.Params) (e : Impl Cipher.sig) (A : Machine 1) (b : Bool) (Dα Dβ : PMF ℕ) :
    PMF (List Bool × Bool) :=
  Dα.bind fun α => Dβ.bind fun β =>
    (KDF.eval pK h (P.elt β) (P.elt (α * β % P.q))).bind fun k =>
      trial p pC e A b (P.elt α) (P.elt β) k

/-- **Game 1** with the sampler `Dα` of `α`: `β, γ ←R Z_q`, `k ← H(g^β, g^γ)`. -/
noncomputable def hyb1 (P : ZpParams) (p : PKE.Params) (pK : KDF.Params) (h : Impl KDF.sig)
    (pC : Cipher.Params) (e : Impl Cipher.sig) (A : Machine 1) (b : Bool) (Dα : PMF ℕ) :
    PMF (List Bool × Bool) :=
  Dα.bind fun α => (uniformZ P.q).bind fun β => (uniformZ P.q).bind fun γ =>
    (KDF.eval pK h (P.elt β) (P.elt γ)).bind fun k => trial p pC e A b (P.elt α) (P.elt β) k

/-- **Game 2** with the samplers `Dα`, `Dβ`: `k ←R {0,1}^ℓ`. -/
noncomputable def hyb2 (P : ZpParams) (p : PKE.Params) (pC : Cipher.Params)
    (e : Impl Cipher.sig) (A : Machine 1) (b : Bool) (Dα Dβ : PMF ℕ) : PMF (List Bool × Bool) :=
  Dα.bind fun α => Dβ.bind fun β => (uniformWord pC.keyLen).bind fun z =>
    trial p pC e A b (P.elt α) (P.elt β) z

/-! ### Implementations with the ElGamal laws -/

/-- **The output laws of an ElGamal implementation** `E_EG` built on the KDF `h` and the cipher
`e`, with the exponent sampler `D` and the secret-key encoding `st`:

* `G()` outputs `(g^α, st α)` for `α ← D`;
* `E(g^α, m)` (for `α` in the support of `D` and a message `m`) draws `β ← D`, `k ← H(g^β, g^{αβ})`,
  `c ← E_s(k, m)` and outputs `encodeTuple [g^β, c]`;
* `D(st α, encodeTuple [g^β, c])`, on an honest ciphertext (`α, β` in the support of `D`, `k` an
  output of `H(g^β, g^{αβ})`, `c` an output of `E_s(k, m)` for a message `m`), outputs `true :: m'`
  for `m' ← D_s(k, c)` (the encoding of the message `m'`, `PKE.encResult`). Since `H` is
  deterministic (`KDF.eval_pure`), recomputing `k` from `g^β` and `α` gives the same key. Only honest
  ciphertexts are constrained: they have bounded length, so a clocked machine can meet the law. -/
structure Laws (P : ZpParams) (p : PKE.Params) (pK : KDF.Params) (h : Impl KDF.sig)
    (pC : Cipher.Params) (e : Impl Cipher.sig) (impl : Impl PKE.sig) (D : PMF ℕ)
    (st : ℕ → List Bool) : Prop where
  keyGen : PKE.keyGen p impl = D.map fun α => (P.elt α, st α)
  enc : ∀ α ∈ D.support, ∀ m, PKE.IsMsg p m →
    PKE.enc p impl (P.elt α) m = D.bind fun β =>
      (KDF.eval pK h (P.elt β) (P.elt (α * β % P.q))).bind fun k =>
        (Cipher.enc pC e k m).map fun c => encodeTuple [P.elt β, c]
  dec : ∀ α ∈ D.support, ∀ β ∈ D.support,
    ∀ k ∈ (KDF.eval pK h (P.elt β) (P.elt (α * β % P.q))).support, ∀ m, PKE.IsMsg p m →
    ∀ c ∈ (Cipher.enc pC e k m).support,
      PKE.dec p impl (st α) (encodeTuple [P.elt β, c]) =
        (Cipher.dec pC e k c).map fun m' => PKE.encResult (some m')

/-- The answer of `hybOracle` to a query, by cases on the query (no-op, or one answer). -/
theorem hybOracle_fresh (p : PKE.Params) (pC : Cipher.Params) (e : Impl Cipher.sig)
    (q : Fin 1 × List Bool) :
    (∀ b v k, hybOracle p pC e b v k q false = PMF.pure ([], false)) ∨
      ∃ m₀ m₁ : List Bool, (PKE.IsMsg p m₀ ∧ PKE.IsMsg p m₁ ∧ m₀.length = m₁.length) ∧
        decodeArgs 2 q.2 = some [m₀, m₁] ∧
        ∀ b v k, hybOracle p pC e b v k q false =
          (Cipher.enc pC e k (if b then m₁ else m₀)).map fun c => (encodeTuple [v, c], true) := by
  rcases hq : decodeArgs 2 q.2 with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩
  · exact Or.inl fun b v k => by simp [hybOracle, hq]
  · exact Or.inl fun b v k => by simp [hybOracle, hq]
  · exact Or.inl fun b v k => by simp [hybOracle, hq]
  · by_cases hv : PKE.IsMsg p m₀ ∧ PKE.IsMsg p m₁ ∧ m₀.length = m₁.length
    · exact Or.inr ⟨m₀, m₁, hv, rfl, fun b v k => by simp [hybOracle, hq, hv]⟩
    · exact Or.inl fun b v k => by simp [hybOracle, hq, hv]
  · exact Or.inl fun b v k => by simp [hybOracle, hq]

/-- **Game 0 is the attack game**: Experiment `b` of Attack Game 11.1 against an implementation
with the ElGamal laws is `hyb0` with both exponents from `D`. -/
theorem ssExp_eq_hyb0 {P : ZpParams} {p : PKE.Params} {pK : KDF.Params} {h : Impl KDF.sig}
    {pC : Cipher.Params} {e : Impl Cipher.sig} {impl : Impl PKE.sig} {D : PMF ℕ}
    {st : ℕ → List Bool} (hl : Laws P p pK h pC e impl D st) (b : Bool) (A : Machine 1) :
    PKE.oneChannelExp p impl (PKE.ssOracle p impl) false b A = hyb0 P p pK h pC e A b D D := by
  unfold PKE.oneChannelExp hyb0
  rw [hl.keyGen, PMF.bind_map]
  refine DH.bind_congr_support D fun α hα => ?_
  simp only [Function.comp_apply]
  have key := OneShot.bind_runWith_factor (PMF.pure ())
    (fun _ => D.bind fun β => (KDF.eval pK h (P.elt β) (P.elt (α * β % P.q))).map
      fun k => (P.elt β, k))
    (fun _ => PKE.ssOracle p impl b (P.elt α)) (fun r => hybOracle p pC e b r.1 r.2)
    (fun _ q => by simp [PKE.ssOracle]) (fun r q => by simp [hybOracle]) (fun q => ?_)
    (fun _ _ q => ?_) (A.machine.runOracle A.time (PKE.view p (P.elt α)))
  · simp only [PMF.pure_bind] at key
    unfold Machine.runWith trial Machine.runWith
    rw [key, PMF.bind_bind]
    refine congrArg _ (funext fun β => ?_)
    rw [PMF.bind_map]
    rfl
  · rcases hybOracle_fresh p pC e q with h0 | ⟨m₀, m₁, -, -, h1⟩
    · exact Or.inl fun r => h0 b r.1 r.2
    · refine Or.inr ⟨fun r => (Cipher.enc pC e r.2 (if b then m₁ else m₀)).map
        fun c => encodeTuple [r.1, c], fun r => ?_⟩
      rw [h1 b r.1 r.2, PMF.map_comp]
      rfl
  · rcases hq : decodeArgs 2 q.2 with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩
    · simp [PKE.ssOracle, PKE.encAnswer, hybOracle, hq]
    · simp [PKE.ssOracle, PKE.encAnswer, hybOracle, hq]
    · simp [PKE.ssOracle, PKE.encAnswer, hybOracle, hq]
    · by_cases hv : PKE.IsMsg p m₀ ∧ PKE.IsMsg p m₁ ∧ m₀.length = m₁.length
      · have hm : PKE.IsMsg p (if b then m₁ else m₀) := by
          cases b <;> simp [hv.1, hv.2.1]
        have e1 : PKE.ssOracle p impl b (P.elt α) q false =
            (PKE.enc p impl (P.elt α) (if b then m₁ else m₀)).map (fun c => (c, true)) := by
          simp [PKE.ssOracle, PKE.encAnswer, hq, hv]
        have e2 : ∀ r : List Bool × List Bool, hybOracle p pC e b r.1 r.2 q false =
            (Cipher.enc pC e r.2 (if b then m₁ else m₀)).map
              (fun c => (encodeTuple [r.1, c], true)) := by
          intro r; simp [hybOracle, hq, hv]
        rw [e1, hl.enc α hα _ hm]
        simp only [e2, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp]
        rfl
      · simp [PKE.ssOracle, PKE.encAnswer, hybOracle, hq, hv]
    · simp [PKE.ssOracle, PKE.encAnswer, hybOracle, hq]

/-! ### The reductions, as laws -/

/-- **The law of the DDH wrapper** `B` of `A` for the bit `b` (the book's `B_ddh` with a fixed
`b`): on the DDH instance `g^α ‖ g^β ‖ g^γ` it outputs `[true]` with the probability that `A`
outputs `1` when its public key is `u = g^α` and its query is answered with `(g^β, E_s(k, m_b))`,
`k ← H(g^β, g^γ)`. -/
def DDHLaw (P : ZpParams) (p : PKE.Params) (pK : KDF.Params) (h : Impl KDF.sig)
    (pC : Cipher.Params) (e : Impl Cipher.sig) (A : Machine 1) (b : Bool) (B : Machine) : Prop :=
  ∀ α β γ : ℕ, B.run (P.elt α ++ P.elt β ++ P.elt γ) [true] =
    ((KDF.eval pK h (P.elt β) (P.elt γ)).bind fun k =>
      trial p pC e A b (P.elt α) (P.elt β) k).toOuterMeasure win

/-- **The law of the KDF wrapper** `B` of `A` for the bit `b` (the book's `B_kdf`): on the KDF
challenge `(x, z)` with `x = g^β` and `|z| = ℓ`, it draws `α ← D` and outputs `[true]` with the
probability that `A` outputs `1` with the public key `g^α` and the answer `(x, E_s(z, m_b))`. -/
def KDFLaw (P : ZpParams) (p : PKE.Params) (pK : KDF.Params) (pC : Cipher.Params)
    (e : Impl Cipher.sig) (D : PMF ℕ) (A : Machine 1) (b : Bool) (B : Machine) : Prop :=
  ∀ (β : ℕ) (z : List Bool), z.length = pK.zLen →
    B.run (encodeTuple [KDF.paramsWord pK, P.elt β, z]) [true] =
      (D.bind fun α => trial p pC e A b (P.elt α) (P.elt β) z).toOuterMeasure win

/-- **The law of the cipher adversary** `B` built from `A` (the book's `B_s`): against the
challenger of Attack Game 2.1 with the bit `b` and the key `z`, it draws `α, β ← D`, gives `A`
the public key `g^α`, forwards `A`'s query and answers `(g^β, c)` with the challenger's `c`; it
outputs `[true]` with the probability that `A` outputs `1`. -/
def SSLaw (P : ZpParams) (p : PKE.Params) (pC : Cipher.Params) (e : Impl Cipher.sig) (D : PMF ℕ)
    (A : Machine 1) (B : Machine 1) : Prop :=
  ∀ (b : Bool) (z : List Bool), z.length = pC.keyLen →
    (B.runWith (Cipher.ssOracle pC e b z) (Cipher.paramsWord pC) false).toOuterMeasure win =
      (D.bind fun α => D.bind fun β => trial p pC e A b (P.elt α) (P.elt β) z).toOuterMeasure win

/-- Probabilities of an event after binds that agree on the support. -/
theorem outer_bind_congr {α β : Type} (μ : PMF α) (R Q : α → PMF β) (E : Set β)
    (h : ∀ a ∈ μ.support, (R a).toOuterMeasure E = (Q a).toOuterMeasure E) :
    (μ.bind R).toOuterMeasure E = (μ.bind Q).toOuterMeasure E := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff μ a).mpr ha, zero_mul, zero_mul]

/-- The DDH wrapper on the real triple plays Game 0 with uniform exponents. -/
theorem ddhReal_accept {P : ZpParams} {p : PKE.Params} {pK : KDF.Params} {h : Impl KDF.sig}
    {pC : Cipher.Params} {e : Impl Cipher.sig} {A : Machine 1} {b : Bool} {B : Machine}
    (hB : DDHLaw P p pK h pC e A b B) :
    B.acceptProb P.desc.ddhReal =
      ((hyb0 P p pK h pC e A b (uniformZ P.q) (uniformZ P.q)).toOuterMeasure win).toReal := by
  unfold Machine.acceptProb
  have e0 : P.desc.ddhReal = (uniformZ P.q).bind fun α => (uniformZ P.q).bind fun β =>
      PMF.pure (P.elt α ++ P.elt β ++ P.elt (α * β % P.q)) := rfl
  rw [e0]
  simp only [PMF.bind_bind, PMF.pure_bind]
  congr 1
  refine bind_apply_eq_outer _ _ _ _ fun α _ => ?_
  exact bind_apply_eq_outer _ _ _ _ fun β _ => hB α β _

/-- The DDH wrapper on the random triple plays Game 1 with a uniform `α`. -/
theorem ddhIdeal_accept {P : ZpParams} {p : PKE.Params} {pK : KDF.Params} {h : Impl KDF.sig}
    {pC : Cipher.Params} {e : Impl Cipher.sig} {A : Machine 1} {b : Bool} {B : Machine}
    (hB : DDHLaw P p pK h pC e A b B) :
    B.acceptProb P.desc.ddhIdeal =
      ((hyb1 P p pK h pC e A b (uniformZ P.q)).toOuterMeasure win).toReal := by
  unfold Machine.acceptProb
  have e0 : P.desc.ddhIdeal = (uniformZ P.q).bind fun α => (uniformZ P.q).bind fun β =>
      (uniformZ P.q).bind fun γ => PMF.pure (P.elt α ++ P.elt β ++ P.elt γ) := rfl
  rw [e0]
  simp only [PMF.bind_bind, PMF.pure_bind]
  congr 1
  refine bind_apply_eq_outer _ _ _ _ fun α _ => ?_
  refine bind_apply_eq_outer _ _ _ _ fun β _ => ?_
  exact bind_apply_eq_outer _ _ _ _ fun γ _ => hB α β γ

/-- The probability of the output `[true]`. -/
theorem prob_eq_true (μ : PMF (List Bool)) :
    prob μ (fun out => out = [true]) = (μ [true]).toReal := by
  unfold prob
  rw [show {a : List Bool | a = [true]} = {[true]} from rfl, PMF.toOuterMeasure_apply_singleton]

/-- `hyb1` with the sampler of `α` moved inside. -/
theorem hyb1_comm (P : ZpParams) (p : PKE.Params) (pK : KDF.Params) (h : Impl KDF.sig)
    (pC : Cipher.Params) (e : Impl Cipher.sig) (A : Machine 1) (b : Bool) (D : PMF ℕ) :
    hyb1 P p pK h pC e A b D = (uniformZ P.q).bind fun β => (uniformZ P.q).bind fun γ =>
      (KDF.eval pK h (P.elt β) (P.elt γ)).bind fun k =>
        D.bind fun α => trial p pC e A b (P.elt α) (P.elt β) k := by
  unfold hyb1
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun β => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun γ => ?_)
  rw [PMF.bind_comm]

/-- `hyb2` with the sampler of `α` moved inside. -/
theorem hyb2_comm (P : ZpParams) (p : PKE.Params) (pC : Cipher.Params) (e : Impl Cipher.sig)
    (A : Machine 1) (b : Bool) (Dα Dβ : PMF ℕ) :
    hyb2 P p pC e A b Dα Dβ = Dβ.bind fun β => (uniformWord pC.keyLen).bind fun z =>
      Dα.bind fun α => trial p pC e A b (P.elt α) (P.elt β) z := by
  unfold hyb2
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun β => ?_)
  rw [PMF.bind_comm]

/-- `hyb2` with the key drawn first. -/
theorem hyb2_key (P : ZpParams) (p : PKE.Params) (pC : Cipher.Params) (e : Impl Cipher.sig)
    (A : Machine 1) (b : Bool) (Dα Dβ : PMF ℕ) :
    hyb2 P p pC e A b Dα Dβ = (uniformWord pC.keyLen).bind fun z =>
      Dα.bind fun α => Dβ.bind fun β => trial p pC e A b (P.elt α) (P.elt β) z := by
  unfold hyb2
  symm
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun α => ?_)
  rw [PMF.bind_comm]

/-- The KDF wrapper on the real KDF challenge plays Game 1 with `α ← D`. -/
theorem kdfReal_eq {P : ZpParams} (hv : P.Valid) {p : PKE.Params} {secK zLen : ℕ}
    {h : Impl KDF.sig} (hWD : KDF.WellDefined (kdfParams P secK zLen) h) {pC : Cipher.Params}
    {e : Impl Cipher.sig} {D : PMF ℕ} {A : Machine 1} {b : Bool} {B : Machine}
    (hB : KDFLaw P p (kdfParams P secK zLen) pC e D A b B) :
    KDF.kdfProb (kdfParams P secK zLen) h false B =
      ((hyb1 P p (kdfParams P secK zLen) h pC e A b D).toOuterMeasure win).toReal := by
  have hq : 1 ≤ P.q := hv.2.1.one_lt.le
  unfold KDF.kdfProb KDF.challenge
  rw [prob_eq_true, uniformX_kdfParams P hv, uniformY_kdfParams P hv, hyb1_comm]
  simp only [Bool.false_eq_true, ite_false, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  congr 1
  refine bind_apply_eq_outer _ _ _ _ fun β hβ => ?_
  refine bind_apply_eq_outer _ _ _ _ fun γ hγ => ?_
  refine bind_apply_eq_outer _ _ _ _ fun z hz => ?_
  exact hB β z (length_of_mem_support_eval hWD
    (elt_mem_groupSet P (lt_of_mem_support_uniformZ hq hβ))
    (elt_mem_groupSet P (lt_of_mem_support_uniformZ hq hγ)) hz)

/-- The KDF wrapper on the ideal KDF challenge plays Game 2 with `α ← D`, `β ←R Z_q`. -/
theorem kdfIdeal_eq {P : ZpParams} (hv : P.Valid) {p : PKE.Params} {secK zLen : ℕ}
    {h : Impl KDF.sig} {msgLens : Finset ℕ} {secS : ℕ} {e : Impl Cipher.sig} {D : PMF ℕ}
    {A : Machine 1} {b : Bool} {B : Machine}
    (hB : KDFLaw P p (kdfParams P secK zLen) (cipherParams secS zLen msgLens) e D A b B) :
    KDF.kdfProb (kdfParams P secK zLen) h true B =
      ((hyb2 P p (cipherParams secS zLen msgLens) e A b D (uniformZ P.q)).toOuterMeasure
        win).toReal := by
  unfold KDF.kdfProb KDF.challenge
  rw [prob_eq_true, uniformX_kdfParams P hv, uniformY_kdfParams P hv, hyb2_comm]
  simp only [ite_true, PMF.bind_map, PMF.bind_bind, Function.comp_def, PMF.bind_const]
  congr 1
  refine bind_apply_eq_outer _ _ _ _ fun β _ => ?_
  refine bind_apply_eq_outer _ _ _ _ fun z hz => ?_
  exact hB β z (BitString.length_of_mem_support_uniformList hz)

/-- The cipher adversary plays Game 2 with both exponents from `D`. -/
theorem ssExp_cipher_eq {P : ZpParams} {p : PKE.Params} {pC : Cipher.Params}
    {e : Impl Cipher.sig} {D : PMF ℕ} {A : Machine 1} {B : Machine 1}
    (hB : SSLaw P p pC e D A B) (b : Bool) :
    outputsOne (Cipher.ssExp pC e b B) =
      ((hyb2 P p pC e A b D D).toOuterMeasure win).toReal := by
  unfold outputsOne prob Cipher.ssExp
  congr 1
  rw [show {x : List Bool × Bool | x.1 = [true]} = win from rfl,
    outer_bind_congr _ _ _ win fun z hz => hB b z (BitString.length_of_mem_support_uniformList hz)]
  rw [hyb2_key]

/-! ### The statistical steps (the sampler is only close to uniform) -/

section Steps

variable (P : ZpParams) (p : PKE.Params) (pK : KDF.Params) (h : Impl KDF.sig)
  (pC : Cipher.Params) (e : Impl Cipher.sig) (A : Machine 1) (b : Bool) {D : PMF ℕ} {c₀ : ℝ}

theorem step0 (hc : 1 ≤ c₀) (hD : ∀ a, D a ≤ ENNReal.ofReal c₀ * uniformZ P.q a) :
    |((hyb0 P p pK h pC e A b D D).toOuterMeasure win).toReal -
      ((hyb0 P p pK h pC e A b (uniformZ P.q) (uniformZ P.q)).toOuterMeasure win).toReal| ≤
      2 * (c₀ - 1) := by
  have h1 := close_of_le hc hD (fun α => D.bind fun β =>
    (KDF.eval pK h (P.elt β) (P.elt (α * β % P.q))).bind fun k =>
      trial p pC e A b (P.elt α) (P.elt β) k) win
  have comm : ∀ Dβ : PMF ℕ, hyb0 P p pK h pC e A b (uniformZ P.q) Dβ =
      Dβ.bind fun β => (uniformZ P.q).bind fun α =>
        (KDF.eval pK h (P.elt β) (P.elt (α * β % P.q))).bind fun k =>
          trial p pC e A b (P.elt α) (P.elt β) k := fun Dβ => by
    unfold hyb0; rw [PMF.bind_comm]
  have h2 := close_of_le hc hD (fun β => (uniformZ P.q).bind fun α =>
    (KDF.eval pK h (P.elt β) (P.elt (α * β % P.q))).bind fun k =>
      trial p pC e A b (P.elt α) (P.elt β) k) win
  rw [← comm, ← comm] at h2
  have := abs_sub_le ((hyb0 P p pK h pC e A b D D).toOuterMeasure win).toReal
    ((hyb0 P p pK h pC e A b (uniformZ P.q) D).toOuterMeasure win).toReal
    ((hyb0 P p pK h pC e A b (uniformZ P.q) (uniformZ P.q)).toOuterMeasure win).toReal
  unfold hyb0 at this h1 h2 ⊢
  linarith

theorem step1 (hc : 1 ≤ c₀) (hD : ∀ a, D a ≤ ENNReal.ofReal c₀ * uniformZ P.q a) :
    |((hyb1 P p pK h pC e A b (uniformZ P.q)).toOuterMeasure win).toReal -
      ((hyb1 P p pK h pC e A b D).toOuterMeasure win).toReal| ≤ c₀ - 1 := by
  rw [abs_sub_comm]
  exact close_of_le hc hD _ win

theorem step2 (hc : 1 ≤ c₀) (hD : ∀ a, D a ≤ ENNReal.ofReal c₀ * uniformZ P.q a) :
    |((hyb2 P p pC e A b D (uniformZ P.q)).toOuterMeasure win).toReal -
      ((hyb2 P p pC e A b D D).toOuterMeasure win).toReal| ≤ c₀ - 1 := by
  rw [hyb2_comm, hyb2_comm, abs_sub_comm]
  exact close_of_le hc hD _ win

end Steps

/-! ### The hybrid argument -/

/-- **The hybrid argument of Theorem 11.5** (with fixed-bit wrappers and the sampler's bias):
`SSadv[A, E_EG] ≤ Σ_b DDHadv[B_ddh,b] + Σ_b KDFadv[B_kdf,b] + SSadv[B_s, E_s] + 8 (c₀ − 1)`. -/
theorem advantage_le {P : ZpParams} (hv : P.Valid) {p : PKE.Params} {secK secS zLen : ℕ}
    {h : Impl KDF.sig} {e : Impl Cipher.sig} {impl : Impl PKE.sig} {D : PMF ℕ}
    {st : ℕ → List Bool} {c₀ : ℝ}
    (hl : Laws P p (kdfParams P secK zLen) h (cipherParams secS zLen p.msgLens) e impl D st)
    (hWD : KDF.WellDefined (kdfParams P secK zLen) h) (hc : 1 ≤ c₀)
    (hD : ∀ a, D a ≤ ENNReal.ofReal c₀ * uniformZ P.q a) (A : Machine 1)
    (Bd Bk : Bool → Machine) (Bs : Machine 1)
    (hBd : ∀ b, DDHLaw P p (kdfParams P secK zLen) h (cipherParams secS zLen p.msgLens) e A b
      (Bd b))
    (hBk : ∀ b, KDFLaw P p (kdfParams P secK zLen) (cipherParams secS zLen p.msgLens) e D A b
      (Bk b))
    (hBs : SSLaw P p (cipherParams secS zLen p.msgLens) e D A Bs) :
    |outputsOne (PKE.oneChannelExp p impl (PKE.ssOracle p impl) false false A) -
        outputsOne (PKE.oneChannelExp p impl (PKE.ssOracle p impl) false true A)| ≤
      |(Bd false).acceptProb P.desc.ddhReal - (Bd false).acceptProb P.desc.ddhIdeal| +
      |(Bd true).acceptProb P.desc.ddhReal - (Bd true).acceptProb P.desc.ddhIdeal| +
      |KDF.kdfProb (kdfParams P secK zLen) h false (Bk false) -
        KDF.kdfProb (kdfParams P secK zLen) h true (Bk false)| +
      |KDF.kdfProb (kdfParams P secK zLen) h false (Bk true) -
        KDF.kdfProb (kdfParams P secK zLen) h true (Bk true)| +
      |outputsOne (Cipher.ssExp (cipherParams secS zLen p.msgLens) e false Bs) -
        outputsOne (Cipher.ssExp (cipherParams secS zLen p.msgLens) e true Bs)| +
      8 * (c₀ - 1) := by
  set pK := kdfParams P secK zLen
  set pC := cipherParams secS zLen p.msgLens
  have key : ∀ b, |outputsOne (PKE.oneChannelExp p impl (PKE.ssOracle p impl) false b A) -
      outputsOne (Cipher.ssExp pC e b Bs)| ≤
      |(Bd b).acceptProb P.desc.ddhReal - (Bd b).acceptProb P.desc.ddhIdeal| +
      |KDF.kdfProb pK h false (Bk b) - KDF.kdfProb pK h true (Bk b)| + 4 * (c₀ - 1) := by
    intro b
    have r0 : outputsOne (PKE.oneChannelExp p impl (PKE.ssOracle p impl) false b A) =
        ((hyb0 P p pK h pC e A b D D).toOuterMeasure win).toReal := by
      rw [ssExp_eq_hyb0 hl b A]; rfl
    rw [r0, ssExp_cipher_eq hBs b, ddhReal_accept (hBd b), ddhIdeal_accept (hBd b),
      kdfReal_eq hv hWD (hBk b), kdfIdeal_eq hv (hBk b)]
    have s0 := abs_le.mp (step0 P p pK h pC e A b hc hD)
    have s1 := abs_le.mp (step1 P p pK h pC e A b hc hD)
    have s2 := abs_le.mp (step2 P p pC e A b hc hD)
    set H0 := ((hyb0 P p pK h pC e A b D D).toOuterMeasure win).toReal
    set H0' := ((hyb0 P p pK h pC e A b (uniformZ P.q) (uniformZ P.q)).toOuterMeasure win).toReal
    set H1' := ((hyb1 P p pK h pC e A b (uniformZ P.q)).toOuterMeasure win).toReal
    set H1 := ((hyb1 P p pK h pC e A b D).toOuterMeasure win).toReal
    set H2' := ((hyb2 P p pC e A b D (uniformZ P.q)).toOuterMeasure win).toReal
    set H2 := ((hyb2 P p pC e A b D D).toOuterMeasure win).toReal
    have a1 := neg_abs_le (H0' - H1')
    have a2 := le_abs_self (H0' - H1')
    have a3 := neg_abs_le (H1 - H2')
    have a4 := le_abs_self (H1 - H2')
    rw [abs_le]
    constructor <;> linarith
  have k0 := abs_le.mp (key false)
  have k1 := abs_le.mp (key true)
  set S0 := outputsOne (Cipher.ssExp pC e false Bs)
  set S1 := outputsOne (Cipher.ssExp pC e true Bs)
  have a1 := neg_abs_le (S0 - S1)
  have a2 := le_abs_self (S0 - S1)
  rw [abs_le]
  constructor <;> linarith

/-- `(y₁ + ⋯ + y₆)² ≤ 6 (y₁² + ⋯ + y₆²)`. -/
theorem sq_sum_six_le (y₁ y₂ y₃ y₄ y₅ y₆ : ℝ) :
    (y₁ + y₂ + y₃ + y₄ + y₅ + y₆) ^ 2 ≤
      6 * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2 + y₅ ^ 2 + y₆ ^ 2) := by
  nlinarith [sq_nonneg (y₁ - y₂), sq_nonneg (y₁ - y₃), sq_nonneg (y₁ - y₄), sq_nonneg (y₁ - y₅),
    sq_nonneg (y₁ - y₆), sq_nonneg (y₂ - y₃), sq_nonneg (y₂ - y₄), sq_nonneg (y₂ - y₅),
    sq_nonneg (y₂ - y₆), sq_nonneg (y₃ - y₄), sq_nonneg (y₃ - y₅), sq_nonneg (y₃ - y₆),
    sq_nonneg (y₄ - y₅), sq_nonneg (y₄ - y₆), sq_nonneg (y₅ - y₆)]

/-- From `2^k · x² ≤ cost B ≤ F · c_A`: `x² ≤ c_A · F / 2^k`. -/
theorem sq_le_of_hard {k F cB cA : ℕ} {x : ℝ} (hh : (2 : ℝ) ^ k * x ^ 2 ≤ cB)
    (hc : cB ≤ F * cA) : x ^ 2 ≤ cA * (F / 2 ^ k) := by
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hc' : (cB : ℝ) ≤ F * cA := by exact_mod_cast hc
  rw [mul_div_assoc', le_div_iff₀ hk]
  nlinarith

/-- **The security bound, with an abstract bound on the cipher adversary.** As
`semanticallySecure_of_reduction`, with the cipher's contribution `σ₃` (`x₅² ≤ cost A · σ₃` for
every adversary of cost at most `F₃ · cost A`) left abstract, so that a perfectly secure cipher can
give `σ₃ = 0`. -/
theorem semanticallySecure_core {P : ZpParams} (hv : P.Valid) {p : PKE.Params}
    {secK secS zLen : ℕ} {h : Impl KDF.sig} {e : Impl Cipher.sig} {impl : Impl PKE.sig}
    {D : PMF ℕ} {st : ℕ → List Bool} {c₀ : ℝ}
    (hl : Laws P p (kdfParams P secK zLen) h (cipherParams secS zLen p.msgLens) e impl D st)
    (hWD : KDF.WellDefined (kdfParams P secK zLen) h) (hc : 1 ≤ c₀)
    (hD : ∀ a, D a ≤ ENNReal.ofReal c₀ * uniformZ P.q a) {k : ℕ} (hddh : DLog.ddh.HardAt P k)
    (hkdf : KDF.SecureKDF (kdfParams P secK zLen) h) (F₁ F₂ F₃ : ℕ) (σ₃ : ℝ)
    (hss : ∀ (B : Machine 1) (cA : ℕ), B.cost ≤ F₃ * cA →
      (outputsOne (Cipher.ssExp (cipherParams secS zLen p.msgLens) e false B) -
        outputsOne (Cipher.ssExp (cipherParams secS zLen p.msgLens) e true B)) ^ 2 ≤ cA * σ₃)
    (hred : ∀ A : Machine 1, ∃ (Bd Bk : Bool → Machine) (Bs : Machine 1),
      (∀ b, DDHLaw P p (kdfParams P secK zLen) h (cipherParams secS zLen p.msgLens) e A b
        (Bd b)) ∧
      (∀ b, KDFLaw P p (kdfParams P secK zLen) (cipherParams secS zLen p.msgLens) e D A b
        (Bk b)) ∧
      SSLaw P p (cipherParams secS zLen p.msgLens) e D A Bs ∧
      (∀ b, (Bd b).cost ≤ F₁ * A.cost) ∧ (∀ b, (Bk b).cost ≤ F₂ * A.cost) ∧
      Bs.cost ≤ F₃ * A.cost)
    (hpar : 6 * (2 : ℝ) ^ p.secBits *
      (2 * (F₁ / 2 ^ k) + 2 * (F₂ / 2 ^ secK) + σ₃ + (8 * (c₀ - 1)) ^ 2) ≤ 1) :
    PKE.SemanticallySecure p impl := by
  intro A
  obtain ⟨Bd, Bk, Bs, hBd, hBk, hBs, cd, ck, cs⟩ := hred A
  have hadv := advantage_le hv hl hWD hc hD A Bd Bk Bs hBd hBk hBs
  set x₁ := (Bd false).acceptProb P.desc.ddhReal - (Bd false).acceptProb P.desc.ddhIdeal
  set x₂ := (Bd true).acceptProb P.desc.ddhReal - (Bd true).acceptProb P.desc.ddhIdeal
  set x₃ := KDF.kdfProb (kdfParams P secK zLen) h false (Bk false) -
    KDF.kdfProb (kdfParams P secK zLen) h true (Bk false)
  set x₄ := KDF.kdfProb (kdfParams P secK zLen) h false (Bk true) -
    KDF.kdfProb (kdfParams P secK zLen) h true (Bk true)
  set x₅ := outputsOne (Cipher.ssExp (cipherParams secS zLen p.msgLens) e false Bs) -
    outputsOne (Cipher.ssExp (cipherParams secS zLen p.msgLens) e true Bs)
  set d := outputsOne (PKE.oneChannelExp p impl (PKE.ssOracle p impl) false false A) -
    outputsOne (PKE.oneChannelExp p impl (PKE.ssOracle p impl) false true A)
  set ε := 8 * (c₀ - 1)
  have hε : 0 ≤ ε := by simp only [ε]; linarith
  have hd2 : d ^ 2 ≤ 6 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 + x₅ ^ 2 + ε ^ 2) := by
    have h1 : d ^ 2 ≤ (|x₁| + |x₂| + |x₃| + |x₄| + |x₅| + ε) ^ 2 := by
      rw [← sq_abs d]
      exact pow_le_pow_left₀ (abs_nonneg d) hadv 2
    have h2 := sq_sum_six_le |x₁| |x₂| |x₃| |x₄| |x₅| ε
    simp only [sq_abs] at h2
    linarith
  have e₁ : x₁ ^ 2 ≤ A.cost * (F₁ / 2 ^ k) := sq_le_of_hard (hddh (Bd false)) (cd false)
  have e₂ : x₂ ^ 2 ≤ A.cost * (F₁ / 2 ^ k) := sq_le_of_hard (hddh (Bd true)) (cd true)
  have e₃ : x₃ ^ 2 ≤ A.cost * (F₂ / 2 ^ secK) := sq_le_of_hard (hkdf (Bk false)) (ck false)
  have e₄ : x₄ ^ 2 ≤ A.cost * (F₂ / 2 ^ secK) := sq_le_of_hard (hkdf (Bk true)) (ck true)
  have e₅ : x₅ ^ 2 ≤ A.cost * σ₃ := hss Bs A.cost cs
  have hA : (1 : ℝ) ≤ A.cost := by exact_mod_cast Machine.one_le_cost A
  have e₆ : ε ^ 2 ≤ A.cost * ε ^ 2 := le_mul_of_one_le_left (sq_nonneg ε) hA
  have hl0 : (0 : ℝ) ≤ 2 ^ p.secBits := by positivity
  unfold IndistBits
  calc (2 : ℝ) ^ p.secBits * d ^ 2
      ≤ 2 ^ p.secBits * (6 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 + x₅ ^ 2 + ε ^ 2)) :=
        mul_le_mul_of_nonneg_left hd2 hl0
    _ ≤ 2 ^ p.secBits * (6 * (A.cost * (2 * (F₁ / 2 ^ k) + 2 * (F₂ / 2 ^ secK) +
          σ₃ + ε ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hl0
        nlinarith
    _ = A.cost * (6 * 2 ^ p.secBits *
          (2 * (F₁ / 2 ^ k) + 2 * (F₂ / 2 ^ secK) + σ₃ + ε ^ 2)) := by ring
    _ ≤ A.cost * 1 := mul_le_mul_of_nonneg_left hpar (by linarith)
    _ = A.cost := mul_one _

/-- **Theorem 11.5, given the wrappers.** An implementation with the ElGamal laws, built on a
well-defined KDF that is secure with `λ_K` bits and a cipher that is semantically secure with
`λ_s` bits, is semantically secure with `λ` bits when DDH has `k` bits at `P`, provided every
adversary `A` has wrappers with the reduction laws and costs at most `F₁ · cost A` (DDH),
`F₂ · cost A` (KDF), `F₃ · cost A` (cipher), and

  `6 · 2^λ · (2 F₁ / 2^k + 2 F₂ / 2^{λ_K} + F₃ / 2^{λ_s} + (8 (c₀ − 1))²) ≤ 1`,

where the exponent sampler `D` is at most `c₀` times uniform on `Z_q`. -/
theorem semanticallySecure_of_reduction {P : ZpParams} (hv : P.Valid) {p : PKE.Params}
    {secK secS zLen : ℕ} {h : Impl KDF.sig} {e : Impl Cipher.sig} {impl : Impl PKE.sig}
    {D : PMF ℕ} {st : ℕ → List Bool} {c₀ : ℝ}
    (hl : Laws P p (kdfParams P secK zLen) h (cipherParams secS zLen p.msgLens) e impl D st)
    (hWD : KDF.WellDefined (kdfParams P secK zLen) h) (hc : 1 ≤ c₀)
    (hD : ∀ a, D a ≤ ENNReal.ofReal c₀ * uniformZ P.q a) {k : ℕ} (hddh : DLog.ddh.HardAt P k)
    (hkdf : KDF.SecureKDF (kdfParams P secK zLen) h)
    (hss : Cipher.SemanticallySecure (cipherParams secS zLen p.msgLens) e) (F₁ F₂ F₃ : ℕ)
    (hred : ∀ A : Machine 1, ∃ (Bd Bk : Bool → Machine) (Bs : Machine 1),
      (∀ b, DDHLaw P p (kdfParams P secK zLen) h (cipherParams secS zLen p.msgLens) e A b
        (Bd b)) ∧
      (∀ b, KDFLaw P p (kdfParams P secK zLen) (cipherParams secS zLen p.msgLens) e D A b
        (Bk b)) ∧
      SSLaw P p (cipherParams secS zLen p.msgLens) e D A Bs ∧
      (∀ b, (Bd b).cost ≤ F₁ * A.cost) ∧ (∀ b, (Bk b).cost ≤ F₂ * A.cost) ∧
      Bs.cost ≤ F₃ * A.cost)
    (hpar : 6 * (2 : ℝ) ^ p.secBits *
      (2 * (F₁ / 2 ^ k) + 2 * (F₂ / 2 ^ secK) + F₃ / 2 ^ secS + (8 * (c₀ - 1)) ^ 2) ≤ 1) :
    PKE.SemanticallySecure p impl :=
  semanticallySecure_core hv hl hWD hc hD hddh hkdf F₁ F₂ F₃ _
    (fun B _ hB => sq_le_of_hard (hss B) hB) hred hpar

/-- **Theorem 11.5 with a perfectly secure cipher** (e.g. the one-time pad): the cipher term
disappears, `6 · 2^λ · (2 F₁ / 2^k + 2 F₂ / 2^{λ_K} + (8 (c₀ − 1))²) ≤ 1` suffices. -/
theorem semanticallySecure_of_perfect {P : ZpParams} (hv : P.Valid) {p : PKE.Params}
    {secK secS zLen : ℕ} {h : Impl KDF.sig} {e : Impl Cipher.sig} {impl : Impl PKE.sig}
    {D : PMF ℕ} {st : ℕ → List Bool} {c₀ : ℝ}
    (hl : Laws P p (kdfParams P secK zLen) h (cipherParams secS zLen p.msgLens) e impl D st)
    (hWD : KDF.WellDefined (kdfParams P secK zLen) h) (hc : 1 ≤ c₀)
    (hD : ∀ a, D a ≤ ENNReal.ofReal c₀ * uniformZ P.q a) {k : ℕ} (hddh : DLog.ddh.HardAt P k)
    (hkdf : KDF.SecureKDF (kdfParams P secK zLen) h)
    (hperf : Cipher.PerfectlySecure (cipherParams secS zLen p.msgLens) e) (F₁ F₂ F₃ : ℕ)
    (hred : ∀ A : Machine 1, ∃ (Bd Bk : Bool → Machine) (Bs : Machine 1),
      (∀ b, DDHLaw P p (kdfParams P secK zLen) h (cipherParams secS zLen p.msgLens) e A b
        (Bd b)) ∧
      (∀ b, KDFLaw P p (kdfParams P secK zLen) (cipherParams secS zLen p.msgLens) e D A b
        (Bk b)) ∧
      SSLaw P p (cipherParams secS zLen p.msgLens) e D A Bs ∧
      (∀ b, (Bd b).cost ≤ F₁ * A.cost) ∧ (∀ b, (Bk b).cost ≤ F₂ * A.cost) ∧
      Bs.cost ≤ F₃ * A.cost)
    (hpar : 6 * (2 : ℝ) ^ p.secBits *
      (2 * (F₁ / 2 ^ k) + 2 * (F₂ / 2 ^ secK) + (8 * (c₀ - 1)) ^ 2) ≤ 1) :
    PKE.SemanticallySecure p impl := by
  refine semanticallySecure_core hv hl hWD hc hD hddh hkdf F₁ F₂ F₃ 0 (fun B _ _ => ?_) hred
    (by simpa using hpar)
  rw [Cipher.ssExp_eq_of_perfectlySecure _ _ hperf B]
  simp

/-! ### Correctness -/

theorem eq_pure_of_apply_eq_one {α : Type} {μ : PMF α} {a : α} (h : μ a = 1) : μ = PMF.pure a := by
  ext x
  by_cases hx : x = a
  · subst hx; simp [h]
  · have hs : x ∉ μ.support := by rw [(PMF.apply_eq_one_iff μ a).mp h]; exact hx
    rw [(PMF.apply_eq_zero_iff μ x).mpr hs, PMF.pure_apply, if_neg hx]

/-- **Correctness** (Definition 11.1): an implementation with the ElGamal laws, on a well-defined
KDF and a correct cipher, with exponents below `q`, decrypts every honest ciphertext to its
message with probability `1`. -/
theorem correct_of_laws {P : ZpParams} (hq : 1 ≤ P.q) {p : PKE.Params} {secK secS zLen : ℕ}
    {h : Impl KDF.sig} {e : Impl Cipher.sig} {impl : Impl PKE.sig} {D : PMF ℕ}
    {st : ℕ → List Bool}
    (hl : Laws P p (kdfParams P secK zLen) h (cipherParams secS zLen p.msgLens) e impl D st)
    (hsup : ∀ β ∈ D.support, β < P.q) (hWD : KDF.WellDefined (kdfParams P secK zLen) h)
    (hC : Cipher.Correct (cipherParams secS zLen p.msgLens) e) : PKE.Correct p impl := by
  intro pk sk m hks hm
  rw [hl.keyGen, PMF.support_map] at hks
  obtain ⟨α, hα, hαe⟩ := hks
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hαe
  have key : (PKE.enc p impl (P.elt α) m).bind (PKE.dec p impl (st α)) =
      PMF.pure (PKE.encResult (some m)) := by
    rw [hl.enc α hα m hm, PMF.bind_bind]
    refine (DH.bind_congr_support D fun β hβ => ?_).trans (PMF.bind_const _ _)
    rw [PMF.bind_bind]
    refine (DH.bind_congr_support _ fun k hk => ?_).trans (PMF.bind_const _ _)
    rw [PMF.bind_map]
    have hkl : k.length = zLen := length_of_mem_support_eval hWD
      (elt_mem_groupSet P (hsup β hβ)) (elt_mem_groupSet P (Nat.mod_lt _ (by omega))) hk
    have e1 : (Cipher.enc (cipherParams secS zLen p.msgLens) e k m).bind
        (PKE.dec p impl (st α) ∘ fun c => encodeTuple [P.elt β, c]) =
        (Cipher.enc (cipherParams secS zLen p.msgLens) e k m).bind fun c =>
          (Cipher.dec (cipherParams secS zLen p.msgLens) e k c).map
            fun m' => PKE.encResult (some m') :=
      DH.bind_congr_support _ fun c hc => hl.dec α hα β hβ k hk m hm c hc
    rw [e1, ← PMF.map_bind]
    have hd : Cipher.decryptLaw (cipherParams secS zLen p.msgLens) e k m = PMF.pure m :=
      eq_pure_of_apply_eq_one (hC k m hkl hm)
    unfold Cipher.decryptLaw at hd
    rw [hd, PMF.pure_map]
  rw [key]
  exact PMF.pure_apply_self _

/-! ### Submissions -/

/-- The registry with the single assumption DDH in `Z_p^*` (`DLog.ddh`). -/
noncomputable def ddhRegistry : Registry := Registry.of (Name := Unit) fun _ => DLog.ddh

/-- The premise "DDH has `k` bits at `P`". -/
def ddhPremise (P : ZpParams) (k : ℕ) : Premise ddhRegistry := ⟨(), P, k⟩

/-- A submission for `PKESemSec p` with the implementation `impl`, the cost bound `N`, no premise
for correctness and the premise `(ddh, P, k)` for semantic security. -/
noncomputable def submission (p : PKE.Params) (P : ZpParams) (impl : Impl PKE.sig) (N k : ℕ) :
    Submission (PKESemSec p) ddhRegistry where
  impl := impl
  deps := fun i : Fin 2 => if i = 0 then [] else [ddhPremise P k]
  N := N

/-- The size parameter of the constructions and reductions: the group width, the coins, the bits
of the parameters, the encoded message space and the costs of the components. -/
def sizeX (P : ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
    (e : Impl Cipher.sig) : ℕ :=
  P.width + t + p.secBits + secK + secS + zLen + (encFinset p.msgLens).length + KDF.cost h +
    Cipher.cost e + 1

/-- The reduction hypothesis of Theorem 11.5 with the cost factors `F₁, F₂, F₃` and the exponent
sampler `D`: every adversary has the three wrappers. -/
def Reductions (P : ZpParams) (p : PKE.Params) (secK secS zLen : ℕ) (h : Impl KDF.sig)
    (e : Impl Cipher.sig) (D : PMF ℕ) (F₁ F₂ F₃ : ℕ) : Prop :=
  ∀ A : Machine 1, ∃ (Bd Bk : Bool → Machine) (Bs : Machine 1),
    (∀ b, DDHLaw P p (kdfParams P secK zLen) h (cipherParams secS zLen p.msgLens) e A b (Bd b)) ∧
    (∀ b, KDFLaw P p (kdfParams P secK zLen) (cipherParams secS zLen p.msgLens) e D A b
      (Bk b)) ∧
    SSLaw P p (cipherParams secS zLen p.msgLens) e D A Bs ∧
    (∀ b, (Bd b).cost ≤ F₁ * A.cost) ∧ (∀ b, (Bk b).cost ≤ F₂ * A.cost) ∧
    Bs.cost ≤ F₃ * A.cost

theorem one_le_sizeX (P : ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
    (e : Impl Cipher.sig) : 1 ≤ sizeX P p secK secS zLen t h e := by
  unfold sizeX; omega

/-- Larger cost factors keep the reduction hypothesis. -/
theorem Reductions.mono {P : ZpParams} {p : PKE.Params} {secK secS zLen : ℕ} {h : Impl KDF.sig}
    {e : Impl Cipher.sig} {D : PMF ℕ} {F₁ F₂ F₃ F₁' F₂' F₃' : ℕ}
    (hr : Reductions P p secK secS zLen h e D F₁ F₂ F₃) (h₁ : F₁ ≤ F₁') (h₂ : F₂ ≤ F₂')
    (h₃ : F₃ ≤ F₃') : Reductions P p secK secS zLen h e D F₁' F₂' F₃' := by
  intro A
  obtain ⟨Bd, Bk, Bs, hd, hk, hs, cd, ck, cs⟩ := hr A
  exact ⟨Bd, Bk, Bs, hd, hk, hs, fun b => (cd b).trans (Nat.mul_le_mul_right _ h₁),
    fun b => (ck b).trans (Nat.mul_le_mul_right _ h₂), cs.trans (Nat.mul_le_mul_right _ h₃)⟩

theorem one_le_c₀ (q t : ℕ) : (1 : ℝ) ≤ 1 + (q : ℝ) / 2 ^ t := by
  have : (0 : ℝ) ≤ (q : ℝ) / 2 ^ t := by positivity
  linarith

/-- **`Spec` for every implementation with the ElGamal laws**, exponents from the fair-coin
sampler `expSampler q t`: correct, and semantically secure with `λ` bits when DDH has `k` bits at
`P`, given a secure KDF, a correct semantically secure cipher, the wrappers, and
`6 · 2^λ · (2 F₁/2^k + 2 F₂/2^{λ_K} + F₃/2^{λ_s} + (8 q/2^t)²) ≤ 1`. -/
theorem spec_of_laws {P : ZpParams} (hv : P.Valid) {p : PKE.Params} {secK secS zLen t : ℕ}
    {h : Impl KDF.sig} {e : Impl Cipher.sig} {impl : Impl PKE.sig} {st : ℕ → List Bool}
    {N k F₁ F₂ F₃ : ℕ}
    (hl : Laws P p (kdfParams P secK zLen) h (cipherParams secS zLen p.msgLens) e impl
      (expSampler P.q t) st)
    (hWD : KDF.WellDefined (kdfParams P secK zLen) h)
    (hkdf : KDF.SecureKDF (kdfParams P secK zLen) h)
    (hC : Cipher.Correct (cipherParams secS zLen p.msgLens) e)
    (hss : Cipher.SemanticallySecure (cipherParams secS zLen p.msgLens) e)
    (hred : Reductions P p secK secS zLen h e (expSampler P.q t) F₁ F₂ F₃)
    (hcost : PKE.cost impl ≤ N)
    (hpar : 6 * (2 : ℝ) ^ p.secBits * (2 * (F₁ / 2 ^ k) + 2 * (F₂ / 2 ^ secK) + F₃ / 2 ^ secS +
      (8 * ((P.q : ℝ) / 2 ^ t)) ^ 2) ≤ 1) :
    Spec (PKESemSec p) ddhRegistry (submission p P impl N k) := by
  have hq : 1 ≤ P.q := hv.2.1.one_lt.le
  refine ⟨fun (i : Fin 2) hi => ?_, hcost⟩
  show (if i = 0 then PKE.Correct p impl else PKE.SemanticallySecure p impl)
  split_ifs with h0
  · exact correct_of_laws hq hl (fun β hβ => lt_of_mem_support_expSampler hq hβ) hWD hC
  · have hd : ddhPremise P k ∈ (submission p P impl N k).deps i := by
      simp [submission, h0]
    have hk : DLog.ddh.HardAt P k := hi _ hd
    refine semanticallySecure_of_reduction hv hl hWD (one_le_c₀ P.q t) (expSampler_le hq t) hk
      hkdf hss F₁ F₂ F₃ hred ?_
    rwa [add_sub_cancel_left]

/-- `Spec` with a perfectly secure cipher (e.g. the one-time pad): the cipher term disappears. -/
theorem spec_of_laws_perfect {P : ZpParams} (hv : P.Valid) {p : PKE.Params}
    {secK secS zLen t : ℕ} {h : Impl KDF.sig} {e : Impl Cipher.sig} {impl : Impl PKE.sig}
    {st : ℕ → List Bool} {N k F₁ F₂ F₃ : ℕ}
    (hl : Laws P p (kdfParams P secK zLen) h (cipherParams secS zLen p.msgLens) e impl
      (expSampler P.q t) st)
    (hWD : KDF.WellDefined (kdfParams P secK zLen) h)
    (hkdf : KDF.SecureKDF (kdfParams P secK zLen) h)
    (hC : Cipher.Correct (cipherParams secS zLen p.msgLens) e)
    (hperf : Cipher.PerfectlySecure (cipherParams secS zLen p.msgLens) e)
    (hred : Reductions P p secK secS zLen h e (expSampler P.q t) F₁ F₂ F₃)
    (hcost : PKE.cost impl ≤ N)
    (hpar : 6 * (2 : ℝ) ^ p.secBits * (2 * (F₁ / 2 ^ k) + 2 * (F₂ / 2 ^ secK) +
      (8 * ((P.q : ℝ) / 2 ^ t)) ^ 2) ≤ 1) :
    Spec (PKESemSec p) ddhRegistry (submission p P impl N k) := by
  have hq : 1 ≤ P.q := hv.2.1.one_lt.le
  refine ⟨fun (i : Fin 2) hi => ?_, hcost⟩
  show (if i = 0 then PKE.Correct p impl else PKE.SemanticallySecure p impl)
  split_ifs with h0
  · exact correct_of_laws hq hl (fun β hβ => lt_of_mem_support_expSampler hq hβ) hWD hC
  · have hd : ddhPremise P k ∈ (submission p P impl N k).deps i := by
      simp [submission, h0]
    have hk : DLog.ddh.HardAt P k := hi _ hd
    refine semanticallySecure_of_perfect hv hl hWD (one_le_c₀ P.q t) (expSampler_le hq t) hk
      hkdf hperf F₁ F₂ F₃ hred ?_
    rwa [add_sub_cancel_left]

/-! ### The bound in bits -/

/-- **The bits of Theorem 11.5.** The parameter condition holds whenever
`2^(λ+6) F₁ ≤ 2^k`, `2^(λ+6) F₂ ≤ 2^{λ_K}`, `2^(λ+5) F₃ ≤ 2^{λ_s}` and `2^(λ+11) q² ≤ 2^{2t}`,
i.e. for
`λ = min(k − log₂ F₁ − 6, λ_K − log₂ F₂ − 6, λ_s − log₂ F₃ − 5, 2t − 2 log₂ q − 11)`. -/
theorem hpar_of_bits {secBits k secK secS t q F₁ F₂ F₃ : ℕ}
    (h1 : 2 ^ (secBits + 6) * F₁ ≤ 2 ^ k) (h2 : 2 ^ (secBits + 6) * F₂ ≤ 2 ^ secK)
    (h3 : 2 ^ (secBits + 5) * F₃ ≤ 2 ^ secS) (h4 : 2 ^ (secBits + 11) * q ^ 2 ≤ 2 ^ (2 * t)) :
    6 * (2 : ℝ) ^ secBits * (2 * ((F₁ : ℝ) / 2 ^ k) + 2 * ((F₂ : ℝ) / 2 ^ secK) +
      (F₃ : ℝ) / 2 ^ secS + (8 * ((q : ℝ) / 2 ^ t)) ^ 2) ≤ 1 := by
  set L : ℝ := 2 ^ secBits with hL
  have hLpos : 0 < L := by positivity
  have r1 : (2 : ℝ) ^ (secBits + 6) * F₁ ≤ 2 ^ k := by exact_mod_cast h1
  have r2 : (2 : ℝ) ^ (secBits + 6) * F₂ ≤ 2 ^ secK := by exact_mod_cast h2
  have r3 : (2 : ℝ) ^ (secBits + 5) * F₃ ≤ 2 ^ secS := by exact_mod_cast h3
  have r4 : (2 : ℝ) ^ (secBits + 11) * (q : ℝ) ^ 2 ≤ 2 ^ (2 * t) := by exact_mod_cast h4
  rw [pow_add] at r1 r2 r3 r4
  rw [← hL] at r1 r2 r3 r4
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hK : (0 : ℝ) < 2 ^ secK := by positivity
  have hS : (0 : ℝ) < 2 ^ secS := by positivity
  have ht : (0 : ℝ) < 2 ^ t := by positivity
  have a1 : 64 * (L * ((F₁ : ℝ) / 2 ^ k)) ≤ 1 := by
    rw [show 64 * (L * ((F₁ : ℝ) / 2 ^ k)) = (L * 2 ^ 6 * F₁) / 2 ^ k by ring,
      div_le_one hk]
    exact r1
  have a2 : 64 * (L * ((F₂ : ℝ) / 2 ^ secK)) ≤ 1 := by
    rw [show 64 * (L * ((F₂ : ℝ) / 2 ^ secK)) = (L * 2 ^ 6 * F₂) / 2 ^ secK by ring,
      div_le_one hK]
    exact r2
  have a3 : 32 * (L * ((F₃ : ℝ) / 2 ^ secS)) ≤ 1 := by
    rw [show 32 * (L * ((F₃ : ℝ) / 2 ^ secS)) = (L * 2 ^ 5 * F₃) / 2 ^ secS by ring,
      div_le_one hS]
    exact r3
  have a4 : 32 * (L * (8 * ((q : ℝ) / 2 ^ t)) ^ 2) ≤ 1 := by
    have e2 : (2 : ℝ) ^ (2 * t) = (2 ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [e2] at r4
    rw [show 32 * (L * (8 * ((q : ℝ) / 2 ^ t)) ^ 2) = (L * 2 ^ 11 * (q : ℝ) ^ 2) / (2 ^ t) ^ 2 by
      field_simp; ring, div_le_one (by positivity)]
    exact r4
  have expand : 6 * L * (2 * ((F₁ : ℝ) / 2 ^ k) + 2 * ((F₂ : ℝ) / 2 ^ secK) +
      (F₃ : ℝ) / 2 ^ secS + (8 * ((q : ℝ) / 2 ^ t)) ^ 2) =
      12 * (L * ((F₁ : ℝ) / 2 ^ k)) + 12 * (L * ((F₂ : ℝ) / 2 ^ secK)) +
        6 * (L * ((F₃ : ℝ) / 2 ^ secS)) + 6 * (L * (8 * ((q : ℝ) / 2 ^ t)) ^ 2) := by ring
  rw [expand]
  linarith

end ElGamal

end Foundations
