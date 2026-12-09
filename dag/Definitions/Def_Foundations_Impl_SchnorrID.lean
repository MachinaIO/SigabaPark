import Definitions.Def_Foundations_ID
import Definitions.Def_Foundations_Impl_Schnorr

/-!
# Schnorr's identification protocol in `Z_p^*`: the output laws, correctness, extraction

Boneh–Shoup (v0.6), Section 19.1 (Fig. 19.1, p. 756): `I_sch = (G, P, V)` over a cyclic group
`G = ⟨g⟩` of prime order `q`, here the order-`q` subgroup of `Z_p^*` of a `DLog.ZpParams`
`P = (p, q, g)`, as an implementation of the three-move identification primitive
`Foundations.ID` (`Def_Foundations_ID`: algorithms `G, P₁, V₁, P₂, V₂`).

| Algorithm | Book | Here (`Laws P p ℓ t impl`) |
| --- | --- | --- |
| `G` | `α ←R Z_q`, `u ← g^α`; `vk = u`, `sk = α` | `α ← expSampler q t`; `(grp (g^α), sc α)` |
| `P₁(sk)` | `α_t ←R Z_q`, `u_t ← g^{α_t}` | `α_t ← expSampler q t`; `(t, pst) = (grp (g^{α_t}), sc α_t)` |
| `V₁(vk, t)` | `c ←R C` | `c ←R {0,1}^ℓ`; `vst = (t, c)` |
| `P₂(sk, pst, c)` | `α_z ← α_t + α c` | `sc ((α_t + α · cval c) mod q)` |
| `V₂(vk, vst, z)` | `g^{α_z} = u_t · u^c` | accept iff `Schnorr.Acc` (decode `t`, `z`, check in `Z_p`) |

The encodings are those of the Sigma protocol (`Def_Foundations_Impl_Schnorr`): group elements
`grp` (`⌊log₂ p⌋ + 1` bits, so `vk = P.elt α`, the DL instance word, `Schnorr.elt_eq`), exponents
`sc`, challenges `c ∈ {0,1}^ℓ` read as `cval c < 2^ℓ ≤ q` (the book's `C ⊆ Z_q`, `N = |C| = 2^ℓ`).

**Sampling.** Exponents are sampled with `t` fair coins (`NumberKit.expSampler q t`), which is
`(1 + q/2^t)`-dominated by the uniform law on `Z_q` (`NumberKit.expSampler_le`); the security
analysis pays the factor `1 + q / 2^t` once (the key) — see `Def_Foundations_Impl_SchnorrID_Direct`.

**What is proved here.** `correct_of_laws` (Definition 18.1: honest runs always accept) and the
algebra of the extraction step of Theorem 19.1 (`exw_eq_of_acc`, p. 757, equation (19.3)): two
accepting conversations `(u_t, c, α_z)`, `(u_t, c', α_z')` for `u = g^α` with `c ≠ c'` give
`α = Δα / Δc`, the extracted word `extWord` (computed from the words `z, z', c, c'`) is `sc α`.
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo DLog NumberKit Schnorr

variable (P : ZpParams)

/-- The verification key of the secret `α`: the word of `g^α` (the DL instance `P.elt α`). -/
def vkOf (α : ℕ) : List Bool := grp P (Schnorr.gen P ^ α).val

/-- The verifier's state: the commitment and the challenge. -/
def vstOf (u c : List Bool) : List Bool := encodeTuple [u, c]

/-- **The output laws of an implementation of Schnorr's identification protocol** with
challenges in `{0,1}^ℓ` and `t` coins per sampled exponent. Only well-formed inputs are
constrained; the decision of `V₂` is constrained on every commitment and response (it must reject
malformed words), through the support of its output law. -/
structure Laws (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig) : Prop where
  gen : ID.gen p impl = (expSampler P.q t).map fun a => (vkOf P a, sc P a)
  prove1 : ∀ a, a < P.q → ID.prove1 p impl (sc P a) =
    (expSampler P.q t).map fun b => (grp P (Schnorr.gen P ^ b).val, sc P b)
  verify1 : ∀ vk u, ID.verify1 p impl vk u = (uniformWord ℓ).map fun c => (c, vstOf u c)
  prove2 : ∀ a b, a < P.q → b < P.q → ∀ c : List Bool, c.length = ℓ →
    ID.prove2 p impl (sc P a) (sc P b) c = PMF.pure (sc P ((b + a * cval c) % P.q))
  verify2 : ∀ (a : ℕ) (u c z : List Bool), c.length = ℓ →
    ∀ o ∈ (ID.verify2 p impl (vkOf P a) (vstOf u c) z).support,
      (o = encBit true ↔ Acc P (Schnorr.gen P ^ a).val u c z)

theorem mem_support_uniformWord {n : ℕ} {c : List Bool} (h : c ∈ (uniformWord n).support) :
    c.length = n := by
  rw [uniformWord, Cslib.BitString.uniformList, PMF.support_map] at h
  obtain ⟨r, -, rfl⟩ := h
  simp

variable {P}

/-- **Correctness** (Definition 18.1, Fig. 19.1): `g^{α_t + α c} = g^{α_t} (g^α)^c`. -/
theorem correct_of_laws {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig} (hv : P.Valid)
    (hl : Laws P p ℓ t impl) : ID.Correct p impl := by
  have := fact_p hv
  have hq := hv.2.1.pos
  intro k hk r hr
  rw [hl.gen, PMF.support_map] at hk
  obtain ⟨a, ha, rfl⟩ := hk
  have haq := lt_of_mem_support_expSampler hq ha
  simp only [ID.honestRun, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hr
  obtain ⟨tp, htp, cv, hcv, z, hz, b, hb, rfl⟩ := hr
  rw [hl.prove1 a haq, PMF.support_map] at htp
  obtain ⟨β, hβ, rfl⟩ := htp
  have hβq := lt_of_mem_support_expSampler hq hβ
  rw [hl.verify1, PMF.support_map] at hcv
  obtain ⟨c, hc, rfl⟩ := hcv
  have hcl := mem_support_uniformWord hc
  rw [hl.prove2 a β haq hβq c hcl, PMF.support_pure, Set.mem_singleton_iff] at hz
  subst hz
  refine ((hl.verify2 a _ c _ hcl b hb).mpr ?_)
  refine ⟨(β + a * cval c) % P.q, (Schnorr.gen P ^ β).val, Nat.mod_lt _ hq, ZMod.val_lt _,
    rfl, rfl, ?_⟩
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, gen_pow_mod hv, pow_add, pow_mul]

/-! ### Extraction (proof of Theorem 19.1, equation (19.3)) -/

variable (P) in
open Classical in
/-- The exponent a response word encodes (`sc a`, `a < q`), or `0`. -/
noncomputable def scDec (z : List Bool) : ℕ :=
  if h : ∃ a, a < P.q ∧ sc P a = z then Classical.choose h else 0

theorem scDec_sc {a : ℕ} (ha : a < P.q) : scDec P (sc P a) = a := by
  have h : ∃ b, b < P.q ∧ sc P b = sc P a := ⟨a, ha, rfl⟩
  rw [scDec, dif_pos h]
  have hs := Classical.choose_spec h
  exact sc_inj P hs.1 ha hs.2

variable (P) in
/-- **The extractor's output** from two conversations `(t, c, z)`, `(t, c', z')`:
`sc (Δα / Δc)` with `Δα = α_z − α_z'`, `Δc = c − c'` in `Z_q` (Example 19.2, `Schnorr.exw`). -/
noncomputable def extWord (c z c' z' : List Bool) : List Bool :=
  sc P (exw P (scDec P z) (scDec P z') (cval c) (cval c'))

/-- **Two accepting conversations with the same commitment and distinct challenges reveal the
secret** (proof of Theorem 19.1, (19.3)): if `g^{α_z} = u_t u^c` and `g^{α_z'} = u_t u^{c'}` with
`u = g^α`, `c ≠ c'` in `{0,1}^ℓ` and `2^ℓ ≤ q`, then `extWord = sc α`. -/
theorem extWord_eq {α : ℕ} (hv : P.Valid) (hα : α < P.q) {ℓ : ℕ} (hcq : 2 ^ ℓ ≤ P.q)
    {u c z c' z' : List Bool} (hc : c.length = ℓ) (hc' : c'.length = ℓ) (hne : c ≠ c')
    (ha : Acc P (Schnorr.gen P ^ α).val u c z) (ha' : Acc P (Schnorr.gen P ^ α).val u c' z') :
    extWord P c z c' z' = sc P α := by
  have := fact_p hv
  have := fact_q hv
  obtain ⟨a, b, haq, hbp, rfl, rfl, he⟩ := ha
  obtain ⟨a', b', haq', hbp', rfl, hb, he'⟩ := ha'
  have hbb := grp_inj P hbp hbp' hb
  subst hbb
  rw [extWord, scDec_sc haq, scDec_sc haq']
  rw [ZMod.natCast_zmod_val] at he he'
  rw [← pow_mul] at he he'
  have hexp : Schnorr.gen P ^ (a + α * cval c') = Schnorr.gen P ^ (a' + α * cval c) := by
    rw [pow_add, pow_add, pow_mul, pow_mul, ← pow_mul, ← pow_mul, he, he']; ring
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
  congr 1
  rw [exw, ← hαq, ZMod.val_natCast, Nat.mod_eq_of_lt hα]

end SchnorrID
end Foundations
