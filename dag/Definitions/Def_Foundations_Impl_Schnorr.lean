import Definitions.Def_Foundations_SigmaStat
import Definitions.Def_Foundations_DLog_Group
import Definitions.Def_Foundations_NumberKit

/-!
# Schnorr's Sigma protocol for the discrete-log relation in `Z_p^*`

Boneh–Shoup (v0.6), Section 19.1 (Schnorr's identification protocol, Fig. 19.1, p. 756) and
Examples 19.1–19.3 (pp. 773–774): for a cyclic group `G = ⟨g⟩` of prime order `q`, the relation
`R = {(α, u) ∈ Z_q × G : g^α = u}`, and the protocol

| Step | Book | Here |
| --- | --- | --- |
| `P₁(α, u)` | `α_t ←R Z_q`, `u_t ← g^{α_t}` | `α_t ← expSampler q t`, output `(u_t, st = α_t)` |
| `V` | `c ←R C ⊆ Z_q` | `c ←R {0,1}^ℓ`, read as the number `cval c < 2^ℓ ≤ q` |
| `P₂` | `α_z ← α_t + α c` | the same, in `Z_q` |
| `V(u, u_t, c, α_z)` | `g^{α_z} = u_t · u^c` | `Acc`: decode `u_t`, `α_z`, check the equation in `Z_p` |
| `Ext` | `Δα / Δc` | `exw`, in `Z_q` |
| `Sim(u, c)` | `α_z ←R Z_q`, `u_t ← g^{α_z} / u^c` | `α_z ← expSampler q t`, the same |

over the order-`q` subgroup of `Z_p^*` of a `DLog.ZpParams` `P = (p, q, g)`
(Def_Foundations_DLog_Group), with group elements encoded as the `w = ⌊log₂ p⌋ + 1`-bit words
`grp` (`P.elt α = grp (g^α)`, `elt_eq`) and exponents as `⌊log₂ q⌋ + 1`-bit words `sc`
(`GroupDesc.encScalar`). The relation is `rel P` (witnesses `Fin q`, statements the group
elements `Stmt P`, description `(p, q, g)`).

## Sampling and the HVZK modelling conclusion

A clocked fair-coin machine samples `Z_q` only approximately: `expSampler q t` reads `t` coins as
`r < 2^t` and outputs `r mod q`. With the same sampler for the prover's `α_t` and the simulator's
`α_z`, the honest `(u_t, α_z)` is the simulator's output evaluated at the coins shifted by
`s = α c mod q` (since `g^{(r + s) mod q} / u^c = g^r`), so the two laws differ on any event by
at most `s / 2^t < q / 2^t` (`shift_close`). Hence:

* `specialSHVZK_of_laws`: **statistical** special HVZK with `λ` bits whenever `q · 2^λ ≤ 2^t`
  (the primitive `Foundations.SigmaProtocolStat`, Def_Foundations_SigmaStat);
* `not_specialHVZK_of_laws`: the book's **exact** special HVZK (`Foundations.SigmaProtocol`,
  equal laws) **fails** for these laws for every `t` when `q` is an odd prime and `ℓ ≥ 1`: equal
  laws would make the sampler invariant under `a ↦ a + 1 mod q` (`expSampler_map_ne_shift`), i.e.
  `q ∣ 2^t`. More generally, a law on `Z_q` invariant under a non-zero shift is uniform, with
  non-dyadic masses `1/q`, so no clocked fair-coin sampler used this way meets the exact notion.
  (The exact notion is met only by simulators that do not follow Example 19.3, e.g. by computing
  `Dlog_g u` by brute force and running the prover: exponential cost.)

## What is proved here, and the open obligation

`Laws P p t impl` states the output laws of the five algorithms (on well-formed inputs; the
verifier on all `t`, `z`, through `Accepting`). From them, for every valid `P`:

* `correct_of_laws` (completeness), `specialSound_of_laws` (special soundness, needs
  `2^ℓ ≤ q` so that distinct challenges are distinct in `Z_q`), `simAccepting_of_laws`,
  `specialSHVZK_of_laws`;
* `spec_of_laws`: `Spec (SigmaProtocolStat (rel P) p) R (submission P p R impl N)` over every
  registry `R`, with no premises (all three propositions are unconditional).

The machines (modular exponentiation and inversion as tape programs, the sampler) are not built
here: their existence with polynomial cost is the theorem node
`Foundations.Schnorr.machines_exist`.
-/

namespace Foundations
namespace Schnorr

open SigabaNeo DLog NumberKit
open scoped ENNReal

/-! ### Words -/

theorem bitsLE_inj {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : bitsLE w a = bitsLE w b) :
    a = b := by
  have hf := List.ofFn_inj.mp h
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < w
  · exact congrFun hf ⟨i, hi⟩
  · have hw : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

/-- The value of a challenge `c ∈ {0,1}^ℓ`, least significant bit first. -/
def cval (c : List Bool) : ℕ := c.foldr (fun b n => b.toNat + 2 * n) 0

theorem cval_cons (b : Bool) (c : List Bool) : cval (b :: c) = b.toNat + 2 * cval c := rfl

theorem cval_lt : ∀ c : List Bool, cval c < 2 ^ c.length
  | [] => by simp [cval]
  | b :: c => by
    rw [cval_cons, List.length_cons, pow_succ]
    have := cval_lt c
    cases b <;> simp <;> omega

theorem cval_inj : ∀ c c' : List Bool, c.length = c'.length → cval c = cval c' → c = c'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b :: c, b' :: c', h, h' => by
    rw [cval_cons, cval_cons] at h'
    have hb : b = b' := by
      cases b <;> cases b' <;> simp only [Bool.toNat_false, Bool.toNat_true] at h' <;>
        first | rfl | omega
    subst hb
    have : cval c = cval c' := by
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] at h' <;> omega
    rw [cval_inj c c' (by simpa using h) this]

theorem cval_replicate_false (n : ℕ) : cval (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, cval_cons, ih]; rfl

/-! ### The group `⟨g⟩ ⊆ Z_p^*` -/

section Group

variable (P : ZpParams)

/-- The generator `g` as an element of `Z_p`. -/
abbrev gen : ZMod P.p := (P.g : ZMod P.p)

/-- The word of a residue `u ∈ [0, p)`: `w = ⌊log₂ p⌋ + 1` bits, least significant first (the
encoding of group elements of `Def_Foundations_DLog_Group`). -/
def grp (u : ℕ) : List Bool := bitsLE P.width u

/-- The word of an exponent `a ∈ Z_q`: `⌊log₂ q⌋ + 1` bits (`GroupDesc.encScalar`). -/
def sc (a : ℕ) : List Bool := P.desc.encScalar a

theorem lt_two_pow_width {u : ℕ} (hu : u < P.p) : u < 2 ^ P.width :=
  lt_trans hu Nat.lt_log2_self

theorem lt_two_pow_scal {a : ℕ} (ha : a < P.q - 1 + 1) : a < 2 ^ (Nat.log2 P.q + 1) := by
  have h1 : P.q < 2 ^ (Nat.log2 P.q + 1) := Nat.lt_log2_self
  omega

theorem sc_inj {a b : ℕ} (ha : a < P.q) (hb : b < P.q) (h : sc P a = sc P b) : a = b :=
  bitsLE_inj (lt_two_pow_scal P (by omega)) (lt_two_pow_scal P (by omega)) h

theorem grp_inj {a b : ℕ} (ha : a < P.p) (hb : b < P.p) (h : grp P a = grp P b) : a = b :=
  bitsLE_inj (lt_two_pow_width P ha) (lt_two_pow_width P hb) h

/-- The encoding of `g^α` used by the discrete-log problems is the word of `g^α ∈ Z_p`. -/
theorem elt_eq (α : ℕ) : P.elt α = grp P (gen P ^ α).val := by
  rw [ZpParams.elt, grp, powMod_eq, gen, ← Nat.cast_pow, ZMod.val_natCast]

variable {P}

theorem fact_p (hv : P.Valid) : Fact P.p.Prime := ⟨hv.1⟩

theorem fact_q (hv : P.Valid) : Fact P.q.Prime := ⟨hv.2.1⟩

theorem gen_pow_q (hv : P.Valid) : gen P ^ P.q = 1 := by
  rw [gen, ← Nat.cast_pow, ← ZMod.natCast_mod, hv.2.2.2.1, Nat.cast_one]

theorem gen_ne_one (hv : P.Valid) : gen P ≠ 1 := by
  intro h
  have h1 : ((P.g : ℕ) : ZMod P.p) = ((1 : ℕ) : ZMod P.p) := by rw [Nat.cast_one]; exact h
  rw [ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.mpr hv.1.one_lt.ne'] at h1
  exact hv.2.2.2.2 h1

theorem gen_ne_zero (hv : P.Valid) : gen P ≠ 0 := by
  intro h
  have h0 := gen_pow_q hv
  rw [h, zero_pow hv.2.1.ne_zero] at h0
  have := fact_p hv
  exact zero_ne_one h0

theorem gen_pow_mod (hv : P.Valid) (n : ℕ) : gen P ^ (n % P.q) = gen P ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n P.q]
  rw [pow_add, pow_mul, gen_pow_q hv, one_pow, mul_one]

theorem orderOf_gen (hv : P.Valid) : orderOf (gen P) = P.q := by
  have := fact_q hv
  exact orderOf_eq_prime (gen_pow_q hv) (gen_ne_one hv)

theorem eq_of_gen_pow_eq (hv : P.Valid) {a b : ℕ} (hab : a ≤ b) (hb : b < P.q)
    (h : gen P ^ a = gen P ^ b) : a = b := by
  have := fact_p hv
  have h1 : gen P ^ a * gen P ^ (b - a) = gen P ^ a * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hab, mul_one, h]
  have h2 := mul_left_cancel₀ (pow_ne_zero a (gen_ne_zero hv)) h1
  have h3 := orderOf_dvd_of_pow_eq_one h2
  rw [orderOf_gen hv] at h3
  rcases Nat.eq_zero_of_dvd_of_lt h3 (by omega) with h4
  omega

/-- `g^m = g^n` in `Z_p` iff `m ≡ n (mod q)`. -/
theorem gen_pow_eq_iff (hv : P.Valid) (m n : ℕ) :
    gen P ^ m = gen P ^ n ↔ (m : ZMod P.q) = (n : ZMod P.q) := by
  rw [ZMod.natCast_eq_natCast_iff', ← gen_pow_mod hv m, ← gen_pow_mod hv n]
  have hq := hv.2.1.pos
  have hm := Nat.mod_lt m hq
  have hn := Nat.mod_lt n hq
  constructor
  · intro h
    rcases le_total (m % P.q) (n % P.q) with hle | hle
    · exact eq_of_gen_pow_eq hv hle hn h
    · exact (eq_of_gen_pow_eq hv hle hm h.symm).symm
  · intro h; rw [h]

end Group

/-! ### The relation `R = {(α, u) : g^α = u}` (Example 19.1) -/

section Relation

variable (P : ZpParams)

/-- The statements: the elements `u = g^α mod p` of the group (with the bound `u < 2^w`, true
for every valid `P`, that makes their encoding injective for every `P`). -/
def Stmt : Type := {u : ℕ // u < 2 ^ P.width ∧ ∃ α : ℕ, u = P.g ^ α % P.p}

/-- **The discrete-log relation of Schnorr's Sigma protocol** (Example 19.1, p. 773): witnesses
`α ∈ Z_q`, statements `u ∈ G = ⟨g⟩`, `(α, u) ∈ R ⟺ g^α = u`. The description given to the
algorithms is `(p, q, g)`, each in `w` bits. -/
def rel : SigmaProtocol.Relation where
  X := Fin (P.q - 1 + 1)
  Y := Stmt P
  encX := ⟨fun a => sc P a.val, fun a b h =>
    Fin.ext (bitsLE_inj (lt_two_pow_scal P a.isLt) (lt_two_pow_scal P b.isLt) h)⟩
  encY := ⟨fun u => grp P u.val, fun u v h =>
    Subtype.ext (bitsLE_inj u.2.1 v.2.1 h)⟩
  rel a u := u.val = P.g ^ a.val % P.p
  desc := encodeTuple [bitsLE P.width P.p, bitsLE P.width P.q, bitsLE P.width P.g]

/-- The accepting conversations (Fig. 19.1): `z` encodes `α_z ∈ Z_q`, `t` encodes `u_t ∈ [0, p)`,
and `g^{α_z} = u_t · u^c` in `Z_p`, with `c` read as a number (`cval`). -/
def Acc (u : ℕ) (t c z : List Bool) : Prop :=
  ∃ a b : ℕ, a < P.q ∧ b < P.p ∧ z = sc P a ∧ t = grp P b ∧
    gen P ^ a = (b : ZMod P.p) * (u : ZMod P.p) ^ cval c

/-- The simulated commitment `u_t = g^{α_z} / u^c` (Example 19.3, p. 774). -/
def simT (u c a : ℕ) : ℕ := (gen P ^ a * ((u : ZMod P.p) ^ c)⁻¹).val

/-- The extracted witness `Δα / Δc ∈ Z_q` (Example 19.2, p. 773). -/
def exw (a a' c c' : ℕ) : ℕ := (((a : ZMod P.q) - a') * ((c : ZMod P.q) - c')⁻¹).val

variable {P}

theorem stmt_cast (y : Stmt P) : ∃ α : ℕ, (y.val : ZMod P.p) = gen P ^ α := by
  obtain ⟨α, hα⟩ := y.2.2
  exact ⟨α, by rw [hα, ZMod.natCast_mod, Nat.cast_pow]⟩

theorem rel_cast {x : (rel P).X} {y : (rel P).Y} (h : (rel P).rel x y) :
    (y.val : ZMod P.p) = gen P ^ x.val := by
  change y.val = P.g ^ x.val % P.p at h
  rw [h, ZMod.natCast_mod, Nat.cast_pow]

theorem stmt_ne_zero (hv : P.Valid) (y : Stmt P) : (y.val : ZMod P.p) ≠ 0 := by
  obtain ⟨α, hα⟩ := stmt_cast y
  have := fact_p hv
  rw [hα]; exact pow_ne_zero _ (gen_ne_zero hv)

end Relation

/-! ### The laws of an implementation of Schnorr's Sigma protocol -/

section Laws

variable (P : ZpParams)

/-- **The output laws of an implementation of Schnorr's Sigma protocol** with `t` coins per
sampled exponent (`expSampler q t`: `t` fair coins read as a number, reduced mod `q`):

* `P₁`: `α_t ← expSampler q t`, output `(u_t, st) = (g^{α_t}, α_t)`;
* `P₂` on the state `α_t < q` and a challenge `c`: output `α_z = α_t + α c mod q`;
* `V`: accepts `(t, c, z)` (for `c ∈ C`) iff `Acc` (decode `t`, `z`, check `g^{α_z} = u_t u^c`);
* `Ext` on `t = u_t`, `z = α_z`, `z' = α_z'` and distinct challenges: output `Δα / Δc`;
* `Sim` on `c ∈ C`: `α_z ← expSampler q t`, output `(g^{α_z} / u^c, α_z)`.

Only well-formed inputs are constrained; the verifier is constrained on every `t`, `z` (it must
reject malformed words), through `Accepting`, so a verifier that outputs any word other than `1`
to reject (e.g. when its clock runs out) qualifies. -/
structure Laws (p : SigmaProtocol.Params) (t : ℕ) (impl : Impl SigmaProtocol.sig) : Prop where
  commit : ∀ (x : (rel P).X) (y : (rel P).Y), SigmaProtocol.commit (R := rel P) p impl x y =
    (expSampler P.q t).map fun a => (grp P (gen P ^ a).val, sc P a)
  respond : ∀ (x : (rel P).X) (y : (rel P).Y) (a : ℕ), a < P.q → ∀ c : List Bool,
    SigmaProtocol.IsChal p c →
      SigmaProtocol.respond (R := rel P) p impl x y (sc P a) c =
        PMF.pure (sc P ((a + x.val * cval c) % P.q))
  verify : ∀ (y : (rel P).Y) (u c z : List Bool), SigmaProtocol.IsChal p c →
    (SigmaProtocol.Accepting (R := rel P) p impl y u c z ↔ Acc P y.val u c z)
  extract : ∀ (y : (rel P).Y) (u c z c' z' : List Bool) (a a' b : ℕ), a < P.q → a' < P.q →
    b < P.p → u = grp P b → z = sc P a → z' = sc P a' → SigmaProtocol.IsChal p c →
    SigmaProtocol.IsChal p c' → c ≠ c' →
      SigmaProtocol.extract (R := rel P) p impl y u c z c' z' =
        PMF.pure (sc P (exw P a a' (cval c) (cval c')))
  simulate : ∀ (y : (rel P).Y) (c : List Bool), SigmaProtocol.IsChal p c →
    SigmaProtocol.simulate (R := rel P) p impl y c =
      (expSampler P.q t).map fun a => (grp P (simT P y.val (cval c) a), sc P a)

theorem bind_congr_on_support {α β : Type} (μ : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext x
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

theorem lt_of_mem_support_expSampler {q t a : ℕ} (hq : 0 < q) (ha : a ∈ (expSampler q t).support) :
    a < q := by
  rw [expSampler, PMF.support_map] at ha
  obtain ⟨r, _, rfl⟩ := ha
  exact Nat.mod_lt _ hq

variable {P}

/-- The law of `(t, z)` in an honest conversation with challenge `c`. -/
theorem honestGiven_eq {p : SigmaProtocol.Params} {t : ℕ} {impl : Impl SigmaProtocol.sig}
    (hv : P.Valid) (hl : Laws P p t impl) (x : (rel P).X) (y : (rel P).Y) (c : List Bool)
    (hc : SigmaProtocol.IsChal p c) :
    SigmaProtocol.honestGiven (R := rel P) p impl x y c =
      (expSampler P.q t).map fun a => (grp P (gen P ^ a).val, sc P ((a + x.val * cval c) % P.q)) := by
  rw [SigmaProtocol.honestGiven, hl.commit, PMF.bind_map, ← PMF.bind_pure_comp]
  refine bind_congr_on_support _ fun a ha => ?_
  have ha' := lt_of_mem_support_expSampler hv.2.1.pos ha
  simp only [Function.comp_apply]
  rw [hl.respond x y a ha' c hc, PMF.pure_map]

/-! ### Completeness, special soundness, the simulator -/

/-- **Completeness** (Fig. 19.1): `g^{α_t + α c} = g^{α_t} (g^α)^c`. -/
theorem correct_of_laws {p : SigmaProtocol.Params} {t : ℕ} {impl : Impl SigmaProtocol.sig}
    (hv : P.Valid) (hl : Laws P p t impl) : SigmaProtocol.Correct (rel P) p impl := by
  have := fact_p hv
  intro x y hxy c hc tz htz
  rw [honestGiven_eq hv hl x y c hc, PMF.support_map] at htz
  obtain ⟨a, _, rfl⟩ := htz
  rw [hl.verify y _ c _ hc]
  refine ⟨(a + x.val * cval c) % P.q, (gen P ^ a).val, Nat.mod_lt _ hv.2.1.pos, ZMod.val_lt _,
    rfl, rfl, ?_⟩
  rw [ZMod.natCast_zmod_val, rel_cast hxy, gen_pow_mod hv, pow_add, pow_mul]

/-- **Special soundness** (Example 19.2): from `g^{α_z} = u_t u^c` and `g^{α_z'} = u_t u^{c'}`
with `c ≠ c'`, `α = Δα / Δc` in `Z_q`; challenges are distinct mod `q` since `2^ℓ ≤ q`. -/
theorem specialSound_of_laws {p : SigmaProtocol.Params} {t : ℕ} {impl : Impl SigmaProtocol.sig}
    (hv : P.Valid) (hcq : 2 ^ p.chalLen ≤ P.q) (hl : Laws P p t impl) :
    SigmaProtocol.SpecialSound (rel P) p impl := by
  have := fact_p hv
  have := fact_q hv
  intro y u c z c' z' hc hc' hne ha ha'
  rw [hl.verify y _ c _ hc] at ha
  rw [hl.verify y _ c' _ hc'] at ha'
  obtain ⟨a, b, haq, hbp, rfl, rfl, he⟩ := ha
  obtain ⟨a', b', haq', hbp', rfl, hb, he'⟩ := ha'
  have hbb := grp_inj P hbp hbp' hb
  subst hbb
  intro w hw
  rw [hl.extract y _ c _ c' _ a a' b haq haq' hbp rfl rfl rfl hc hc' hne, PMF.support_pure,
    Set.mem_singleton_iff] at hw
  subst hw
  obtain ⟨α, hα⟩ := y.2.2
  have hy : (y.val : ZMod P.p) = gen P ^ α := by rw [hα, ZMod.natCast_mod, Nat.cast_pow]
  rw [hy, ← pow_mul] at he he'
  -- `g^{a + α c'} = g^{a' + α c}`
  have hexp : gen P ^ (a + α * cval c') = gen P ^ (a' + α * cval c) := by
    rw [pow_add, pow_add, he, he']; ring
  rw [gen_pow_eq_iff hv] at hexp
  push_cast at hexp
  have hcne : (cval c : ZMod P.q) - cval c' ≠ 0 := by
    intro h0
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff'] at h0
    have h1 := cval_lt c
    have h2 := cval_lt c'
    rw [hc] at h1
    rw [hc'] at h2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h0
    exact hne (cval_inj c c' (by rw [hc, hc']) h0)
  have hαq : (α : ZMod P.q) = ((a : ZMod P.q) - a') * ((cval c : ZMod P.q) - cval c')⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hcne]
    linear_combination -hexp
  refine ⟨⟨exw P a a' (cval c) (cval c'), by
    unfold exw
    have := ZMod.val_lt (((a : ZMod P.q) - (a' : ZMod P.q)) *
      ((cval c : ZMod P.q) - (cval c' : ZMod P.q))⁻¹)
    omega⟩,
    rfl, ?_⟩
  change y.val = P.g ^ (exw P a a' (cval c) (cval c')) % P.p
  rw [hα, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_pow]
  change gen P ^ α = gen P ^ _
  rw [gen_pow_eq_iff hv, exw, ZMod.natCast_zmod_val, hαq]

/-- **The simulator's conversations are accepting** (Example 19.3, item (i)):
`g^{α_z} = (g^{α_z} / u^c) · u^c` for every group element `u`. -/
theorem simAccepting_of_laws {p : SigmaProtocol.Params} {t : ℕ} {impl : Impl SigmaProtocol.sig}
    (hv : P.Valid) (hl : Laws P p t impl) : SigmaProtocol.SimAccepting (rel P) p impl := by
  have := fact_p hv
  intro y c hc tz htz
  rw [hl.simulate y c hc, PMF.support_map] at htz
  obtain ⟨a, ha, rfl⟩ := htz
  rw [hl.verify y _ c _ hc]
  refine ⟨a, simT P y.val (cval c) a, lt_of_mem_support_expSampler hv.2.1.pos ha, ZMod.val_lt _,
    rfl, rfl, ?_⟩
  rw [simT, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ (pow_ne_zero _ (stmt_ne_zero hv y))]

end Laws

/-! ### Counting with `t` fair coins -/

section Counting

theorem sum_range_le_card {g : ℕ → ℕ} (hg : ∀ m, g m ≤ 1) (s : ℕ) :
    ∑ x ∈ Finset.range s, g x ≤ s :=
  calc ∑ x ∈ Finset.range s, g x ≤ ∑ _x ∈ Finset.range s, 1 := Finset.sum_le_sum fun x _ => hg x
    _ = s := by simp

/-- Shifting a `0/1` sequence by `s` changes its sum over `[0, N)` by at most `s`. -/
theorem shift_count (I : ℕ → ℕ) (hI : ∀ m, I m ≤ 1) (N s : ℕ) :
    ∑ r ∈ Finset.range N, I (r + s) ≤ ∑ r ∈ Finset.range N, I r + s ∧
      ∑ r ∈ Finset.range N, I r ≤ ∑ r ∈ Finset.range N, I (r + s) + s := by
  have h1 := Finset.sum_range_add I s N
  have h2 := Finset.sum_range_add I N s
  rw [add_comm s N] at h1
  have e : ∑ x ∈ Finset.range N, I (s + x) = ∑ r ∈ Finset.range N, I (r + s) :=
    Finset.sum_congr rfl fun x _ => by rw [add_comm]
  rw [e] at h1
  have b1 : ∑ x ∈ Finset.range s, I x ≤ s := sum_range_le_card hI s
  have b2 : ∑ x ∈ Finset.range s, I (N + x) ≤ s := sum_range_le_card (fun _ => hI _) s
  omega

open Classical in
/-- The probability of an event under `f(r)`, `r ←R {0, …, N − 1}`: a count over `N`. -/
theorem toOuterMeasure_unif_map {β : Type} (N : ℕ) [NeZero N] (g : Fin N → β) (f : ℕ → β)
    (hg : ∀ r, g r = f r.val) (E : Set β) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin N)).map g).toOuterMeasure E =
      ((∑ r ∈ Finset.range N, if f r ∈ E then 1 else 0 : ℕ) : ℝ≥0∞) / N := by
  have : g = fun r => f r.val := funext hg
  subst this
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype]
  simp only [Set.indicator, Set.mem_preimage, Cslib.Probability.PMF.uniformOfFintype_apply,
    Fintype.card_fin]
  rw [← Fin.sum_univ_eq_sum_range (fun r => if f r ∈ E then 1 else 0) N, Nat.cast_sum,
    ENNReal.div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

open Classical in
/-- **Shifting the coins' value by `s` moves every probability by at most `s / 2^t`.** -/
theorem shift_close {β : Type} (t s : ℕ) (G : ℕ → β) (E : Set β) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ t))).map fun r => G (r.val + s)).toOuterMeasure E
        ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ t))).map fun r => G r.val).toOuterMeasure E
          + (s : ℝ≥0∞) / 2 ^ t ∧
      ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ t))).map fun r => G r.val).toOuterMeasure E
        ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ t))).map fun r => G (r.val + s)).toOuterMeasure E
          + (s : ℝ≥0∞) / 2 ^ t := by
  rw [toOuterMeasure_unif_map (2 ^ t) _ (fun m => G (m + s)) (fun _ => rfl),
    toOuterMeasure_unif_map (2 ^ t) _ G (fun _ => rfl)]
  obtain ⟨c1, c2⟩ := shift_count (fun m => if G m ∈ E then 1 else 0)
    (fun m => by split_ifs <;> simp) (2 ^ t) s
  have hN : (((2 ^ t : ℕ)) : ℝ≥0∞) = 2 ^ t := by push_cast; rfl
  rw [hN]
  constructor
  · calc _ ≤ (((∑ r ∈ Finset.range (2 ^ t), if G r ∈ E then 1 else 0) + s : ℕ) : ℝ≥0∞) / 2 ^ t :=
          ENNReal.div_le_div_right (by exact_mod_cast c1) _
      _ = _ := by rw [Nat.cast_add, ENNReal.add_div]
  · calc _ ≤ (((∑ r ∈ Finset.range (2 ^ t), if G (r + s) ∈ E then 1 else 0) + s : ℕ) : ℝ≥0∞) /
            2 ^ t := ENNReal.div_le_div_right (by exact_mod_cast c2) _
      _ = _ := by rw [Nat.cast_add, ENNReal.add_div]

theorem div_le_eps {s q t k : ℕ} (hs : s ≤ q) (h : q * 2 ^ k ≤ 2 ^ t) :
    (s : ℝ≥0∞) / 2 ^ t ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  have h0 : ((2 : ℝ≥0∞) ^ k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have ht : ((2 : ℝ≥0∞) ^ k) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [ENNReal.div_le_iff_le_mul (Or.inl (pow_ne_zero _ two_ne_zero))
    (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
  have hle : ((s * 2 ^ k : ℕ) : ℝ≥0∞) ≤ ((2 ^ t : ℕ) : ℝ≥0∞) := by
    exact_mod_cast le_trans (Nat.mul_le_mul_right _ hs) h
  push_cast at hle
  calc (s : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ k)⁻¹ * (s * 2 ^ k) := by
        rw [mul_comm (s : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]
    _ ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ * 2 ^ t := by gcongr

end Counting

/-! ### Statistical special HVZK -/

section HVZK

variable {P : ZpParams}

/-- **Statistical special HVZK** (Example 19.3 with the fair-coin sampler): with
`α_t, α_z ← expSampler q t`, the honest `(u_t, α_z)` is the simulator's output at the shifted
coins `r + (α c mod q)`, so the two laws are within `q / 2^t ≤ 2^{−λ}` on every event. -/
theorem specialSHVZK_of_laws {p : SigmaProtocol.Params} {t : ℕ} {impl : Impl SigmaProtocol.sig}
    (hv : P.Valid) (hst : P.q * 2 ^ p.secBits ≤ 2 ^ t) (hl : Laws P p t impl) :
    SigmaProtocol.SpecialSHVZK (rel P) p impl := by
  have := fact_p hv
  refine ⟨simAccepting_of_laws hv hl, fun x y hxy c hc => ?_⟩
  rw [hl.simulate y c hc, honestGiven_eq hv hl x y c hc]
  set F : ℕ → List Bool × List Bool := fun a => (grp P (simT P y.val (cval c) a), sc P a) with hF
  set s := (x.val * cval c) % P.q with hs
  have hsq : s ≤ P.q := (Nat.mod_lt _ hv.2.1.pos).le
  have hsim : (expSampler P.q t).map F =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ t))).map fun r => F (r.val % P.q) := by
    rw [expSampler, PMF.map_comp]; rfl
  have hhon : ((expSampler P.q t).map fun a =>
      (grp P (gen P ^ a).val, sc P ((a + x.val * cval c) % P.q))) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ t))).map
        fun r => F ((r.val + s) % P.q) := by
    rw [expSampler, PMF.map_comp]
    congr 1
    funext r
    simp only [Function.comp_apply, hF]
    have e : (r.val % P.q + x.val * cval c) % P.q = (r.val + s) % P.q := by
      rw [hs, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [e]
    congr 2
    rw [simT, gen_pow_mod hv, gen_pow_mod hv, pow_add, hs, gen_pow_mod hv, rel_cast hxy, pow_mul,
      mul_inv_cancel_right₀ (pow_ne_zero _ (pow_ne_zero _ (gen_ne_zero hv)))]
  rw [hsim, hhon]
  intro E
  obtain ⟨h1, h2⟩ := shift_close t s (fun m => F (m % P.q)) E
  have hε := div_le_eps hsq hst
  exact ⟨h2.trans (add_le_add le_rfl hε), h1.trans (add_le_add le_rfl hε)⟩

/-! ### Exact special HVZK fails -/

open Classical in
/-- **No fair-coin sampler `expSampler q t` is invariant under the shift `a ↦ a + 1 mod q`** for an
odd prime `q`, even seen through an injective encoding: equal laws would give
`#{r < 2^t : r ≡ 0} = #{r < 2^t : r + 1 ≡ 0} (mod q)`, i.e. `q ∣ 2^t`. -/
theorem expSampler_map_ne_shift {β : Type} {q t : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (A B : ℕ → β × List Bool) (enc : ℕ → List Bool)
    (henc : ∀ a b, a < q → b < q → enc a = enc b → a = b)
    (hA : ∀ a, (A a).2 = enc a) (hB : ∀ a, (B a).2 = enc ((a + 1) % q)) :
    (expSampler q t).map A ≠ (expSampler q t).map B := by
  intro e
  have hq0 : 0 < q := hq.pos
  have e3 := congrArg (fun μ : PMF (β × List Bool) => μ.toOuterMeasure {tz | tz.2 = enc 0}) e
  simp only [expSampler, PMF.map_comp] at e3
  rw [toOuterMeasure_unif_map (2 ^ t) (A ∘ fun r => r.val % q) (fun m => A (m % q)) (fun _ => rfl),
    toOuterMeasure_unif_map (2 ^ t) (B ∘ fun r => r.val % q) (fun m => B (m % q))
      (fun _ => rfl)] at e3
  have key : ∀ m, (enc (m % q) = enc 0 ↔ m % q = 0) := fun m =>
    ⟨fun h => henc _ _ (Nat.mod_lt _ hq0) hq0 h, fun h => by rw [h]⟩
  have e4 : ∀ m, (m % q + 1) % q = (m + 1) % q := fun m => by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  simp only [Set.mem_ofPred_eq, hA, hB, e4, key] at e3
  have hN0 : ((2 ^ t : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (pow_pos two_pos t).ne'
  have hNt : ((2 ^ t : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have e5 := congrArg (· * ((2 ^ t : ℕ) : ℝ≥0∞)) e3
  simp only [ENNReal.div_mul_cancel hN0 hNt, Nat.cast_inj] at e5
  have s1 := Finset.sum_range_succ (fun m => if m % q = 0 then 1 else 0) (2 ^ t)
  have s2 := Finset.sum_range_succ' (fun m => if m % q = 0 then 1 else 0) (2 ^ t)
  simp only [Nat.zero_mod, ite_true] at s2
  have hdiv : 2 ^ t % q = 0 := by
    by_contra hne
    simp only [hne, ite_false] at s1
    omega
  have hd : q ∣ 2 ^ t := Nat.dvd_of_mod_eq_zero hdiv
  have h2 := Nat.le_of_dvd two_pos (hq.dvd_of_dvd_pow hd)
  have := hq.two_le
  omega

/-- **The book's exact special HVZK fails for these laws** when `q` is an odd prime and `ℓ ≥ 1`:
with the witness `α = 1` and the challenge `c = 1`, the simulated `α_z ← expSampler q t` and the
honest `α_t + 1 mod q`, `α_t ← expSampler q t`, have different laws
(`expSampler_map_ne_shift`). -/
theorem not_specialHVZK_of_laws {p : SigmaProtocol.Params} {t : ℕ} {impl : Impl SigmaProtocol.sig}
    (hv : P.Valid) (hq2 : P.q ≠ 2) (hℓ : 1 ≤ p.chalLen) (hl : Laws P p t impl) :
    ¬ SigmaProtocol.SpecialHVZK (rel P) p impl := by
  rintro ⟨_, h⟩
  have hq1 : 1 < P.q := hv.2.1.one_lt
  let x : (rel P).X := ⟨1, by omega⟩
  let y : (rel P).Y := ⟨P.g ^ 1 % P.p, lt_two_pow_width P (Nat.mod_lt _ hv.1.pos), 1, rfl⟩
  let c := true :: List.replicate (p.chalLen - 1) false
  have hc : SigmaProtocol.IsChal p c := by
    simp only [SigmaProtocol.IsChal, c, List.length_cons, List.length_replicate]; omega
  have hcv : cval c = 1 := by simp only [c, cval_cons, cval_replicate_false]; rfl
  have hx1 : x.val = 1 := rfl
  have e := h x y rfl c hc
  rw [hl.simulate y c hc, honestGiven_eq hv hl x y c hc] at e
  refine expSampler_map_ne_shift hv.2.1 hq2 _ _ (sc P)
    (fun a b ha hb hab => sc_inj P ha hb hab) (fun _ => rfl) (fun a => ?_) e
  simp only [hx1, hcv, one_mul]

end HVZK

/-! ### Submissions -/

/-- A submission for `SigmaProtocolStat (rel P) p` over any registry: the implementation `impl`,
no premises (all three propositions are unconditional), the cost bound `N`. -/
noncomputable def submission (P : ZpParams) (p : SigmaProtocol.Params) (R : Registry)
    (impl : Impl SigmaProtocol.sig) (N : ℕ) : Submission (SigmaProtocolStat (rel P) p) R where
  impl := impl
  deps := fun _ => []
  N := N

/-- **`Spec` for every implementation with Schnorr's laws**: complete, specially sound when
`2^ℓ ≤ q`, and statistically special HVZK with `λ` bits when `q · 2^λ ≤ 2^t`; no premises. -/
theorem spec_of_laws (P : ZpParams) (p : SigmaProtocol.Params) (R : Registry)
    (impl : Impl SigmaProtocol.sig) (t N : ℕ) (hv : P.Valid) (hcq : 2 ^ p.chalLen ≤ P.q)
    (hst : P.q * 2 ^ p.secBits ≤ 2 ^ t) (hl : Laws P p t impl)
    (hcost : SigmaProtocol.cost impl ≤ N) :
    Spec (SigmaProtocolStat (rel P) p) R (submission P p R impl N) := by
  refine ⟨fun (i : Fin 3) _ => ?_, hcost⟩
  show (if i = 0 then SigmaProtocol.Correct (rel P) p impl
    else if i = 1 then SigmaProtocol.SpecialSound (rel P) p impl
    else SigmaProtocol.SpecialSHVZK (rel P) p impl)
  split_ifs
  · exact correct_of_laws hv hl
  · exact specialSound_of_laws hv hcq hl
  · exact specialSHVZK_of_laws hv hst hl

end Schnorr
end Foundations
