import Definitions.Def_Foundations_CramerShoup_View

/-!
# The Cramer–Shoup scheme `E_CS`: the algebra of Lemma 12.8

Support for (12.27) of Boneh–Shoup (v0.6), the proof of Theorem 12.9 (p. 492), from Lemma 12.8
(universal₂ projective hashing, p. 488):

* `quad_inj`: **the linear map of Lemma 12.8 is injective.** For `γ ≠ αβ`, `b̂ ≠ α â` and
  `ρ̂ ≠ ρ`, the map `(σ₁, τ₁, σ₂, τ₂) ↦ (log h₁, log h₂, log z', log f'(g^â, g^b̂, ρ̂))` on `Z_q⁴`,
  with `h₁ = g^{σ₁} u^{τ₁}`, `h₂ = g^{σ₂} u^{τ₂}`, `z' = f'(g^β, g^γ, ρ)`, is injective (its
  determinant is `(γ − αβ)(b̂ − α â)(ρ̂ − ρ)`): given the public key and the challenge, at most one
  key quadruple lets a query off `L_u` without a collision pass the check.
* `rhoOf_ne`: distinct digests of `t` bits with `2^t ≤ q` give distinct `ρ` (`digestVal`).
* `quadL_apply`, `quadL_le`, `quadL_support`: the law of four uniform exponents.
-/

namespace Foundations

open SigabaNeo Cslib DLog NumberKit
open scoped ENNReal

namespace CramerShoup

variable (C : Comp)

/-! ### Linear algebra over `Z_q` -/

theorem cast_eq_of_mod {q a b : ℕ} (h : a % q = b % q) : (a : ZMod q) = b :=
  (ZMod.natCast_eq_natCast_iff' a b q).mpr h

theorem eq_of_cast {q a b : ℕ} (ha : a < q) (hb : b < q) (h : (a : ZMod q) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b q).mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem cast_ne_of_ne {q a b : ℕ} (ha : a < q) (h : a ≠ b % q) : (a : ZMod q) ≠ b := by
  intro e
  have := (ZMod.natCast_eq_natCast_iff' a b q).mp e
  rw [Nat.mod_eq_of_lt ha] at this
  exact h this

/-- **Lemma 12.8's injectivity.** -/
theorem quad_inj (hq : C.P.q.Prime) (s : List Bool) (σ τ : ℕ) {α β γ a b ρ ρ' : ℕ}
    (hγ : γ < C.P.q) (hγne : γ ≠ α * β % C.P.q) (hb : b < C.P.q) (hbne : b ≠ α * a % C.P.q)
    (hρ : ρ < C.P.q) (hρ' : ρ' < C.P.q) (hne : ρ ≠ ρ') {x x' : ℕ × ℕ × ℕ × ℕ}
    (hx : x.1 < C.P.q ∧ x.2.1 < C.P.q ∧ x.2.2.1 < C.P.q ∧ x.2.2.2 < C.P.q)
    (hx' : x'.1 < C.P.q ∧ x'.2.1 < C.P.q ∧ x'.2.2.1 < C.P.q ∧ x'.2.2.2 < C.P.q)
    (e1 : h1E C α (mk s σ τ x) = h1E C α (mk s σ τ x'))
    (e2 : h2E C α (mk s σ τ x) = h2E C α (mk s σ τ x'))
    (e3 : fpE C (mk s σ τ x) β γ ρ = fpE C (mk s σ τ x') β γ ρ)
    (e4 : fpE C (mk s σ τ x) a b ρ' = fpE C (mk s σ τ x') a b ρ') : x = x' := by
  haveI := Fact.mk hq
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := x'
  simp only [h1E, h2E, fpE, mk] at e1 e2 e3 e4 hx hx'
  have f1 := cast_eq_of_mod e1
  have f2 := cast_eq_of_mod e2
  have f3 := cast_eq_of_mod e3
  have f4 := cast_eq_of_mod e4
  push_cast at f1 f2 f3 f4
  have gγ : (γ : ZMod C.P.q) - α * β ≠ 0 := sub_ne_zero.mpr (by
    have := cast_ne_of_ne hγ hγne; push_cast at this; exact this)
  have gb : (b : ZMod C.P.q) - α * a ≠ 0 := sub_ne_zero.mpr (by
    have := cast_ne_of_ne hb hbne; push_cast at this; exact this)
  have gρ : (ρ : ZMod C.P.q) - ρ' ≠ 0 := sub_ne_zero.mpr fun h => hne (eq_of_cast hρ hρ' h)
  have k3 : ((γ : ZMod C.P.q) - α * β) * ((x2 - y2) + ρ * (x4 - y4)) = 0 := by
    linear_combination f3 - (β : ZMod C.P.q) * f1 - (β : ZMod C.P.q) * ρ * f2
  have k4 : ((b : ZMod C.P.q) - α * a) * ((x2 - y2) + ρ' * (x4 - y4)) = 0 := by
    linear_combination f4 - (a : ZMod C.P.q) * f1 - (a : ZMod C.P.q) * ρ' * f2
  have m3 := (mul_eq_zero.mp k3).resolve_left gγ
  have m4 := (mul_eq_zero.mp k4).resolve_left gb
  have k5 : ((ρ : ZMod C.P.q) - ρ') * (x4 - y4) = 0 := by linear_combination m3 - m4
  have d4 : (x4 : ZMod C.P.q) = y4 := sub_eq_zero.mp ((mul_eq_zero.mp k5).resolve_left gρ)
  have d2 : (x2 : ZMod C.P.q) = y2 := by linear_combination m3 - (ρ : ZMod C.P.q) * d4
  have d1 : (x1 : ZMod C.P.q) = y1 := by linear_combination f1 - (α : ZMod C.P.q) * d2
  have d3 : (x3 : ZMod C.P.q) = y3 := by linear_combination f2 - (α : ZMod C.P.q) * d4
  rw [eq_of_cast hx.1 hx'.1 d1, eq_of_cast hx.2.1 hx'.2.1 d2, eq_of_cast hx.2.2.1 hx'.2.2.1 d3,
    eq_of_cast hx.2.2.2 hx'.2.2.2 d4]

/-! ### Digests -/

theorem digestVal_lt (l : List Bool) : digestVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [digestVal]
  | cons b d ih => simp only [digestVal, List.length_cons, pow_succ]; split_ifs <;> omega

theorem digestVal_inj : ∀ (l l' : List Bool), l.length = l'.length →
    digestVal l = digestVal l' → l = l'
  | [], [], _, _ => rfl
  | b :: d, b' :: d', hl, he => by
    simp only [digestVal] at he
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hbb : b = b' := by cases b <;> cases b' <;> simp at he ⊢ <;> omega
    subst hbb
    have : digestVal d = digestVal d' := by split_ifs at he <;> omega
    rw [digestVal_inj d d' hl this]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem dig_length (hWD : TCRHash.WellDefined C.pH C.hH) {s m : List Bool}
    (hs : s.length = C.pH.keyLen) (hm : TCRHash.IsMsg C.pH m) :
    (dig C s m).length = C.pH.digestLen := by
  have h := hWD s m hs hm
  rw [hash_eq_dig] at h
  unfold prob at h
  rw [PMF.toOuterMeasure_pure_apply] at h
  by_contra hne
  simp [hne] at h

/-- Distinct digests give distinct `ρ`. -/
theorem rhoOf_ne (hdig : 2 ^ C.pH.digestLen ≤ C.P.q) (hWD : TCRHash.WellDefined C.pH C.hH)
    (hM : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a, C.P.elt b]))
    {s : List Bool} (hs : s.length = C.pH.keyLen) {v w v' w' : List Bool}
    (hv : InG C v) (hw : InG C w) (hv' : InG C v') (hw' : InG C w')
    (hd : dig C s (encodeTuple [v, w]) ≠ dig C s (encodeTuple [v', w'])) :
    rhoOf C s v w ≠ rhoOf C s v' w' := by
  obtain ⟨a, ha, rfl⟩ := hv
  obtain ⟨b, hb, rfl⟩ := hw
  obtain ⟨a', ha', rfl⟩ := hv'
  obtain ⟨b', hb', rfl⟩ := hw'
  have l1 := dig_length C hWD hs (hM a b ha hb)
  have l2 := dig_length C hWD hs (hM a' b' ha' hb')
  unfold rhoOf
  have t1 := digestVal_lt (dig C s (encodeTuple [C.P.elt a, C.P.elt b]))
  have t2 := digestVal_lt (dig C s (encodeTuple [C.P.elt a', C.P.elt b']))
  rw [l1] at t1
  rw [l2] at t2
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le t1 hdig), Nat.mod_eq_of_lt (lt_of_lt_of_le t2 hdig)]
  exact fun e => hd (digestVal_inj _ _ (l1.trans l2.symm) e)

/-! ### Four uniform exponents -/

theorem quadL_apply (D : PMF ℕ) (x : ℕ × ℕ × ℕ × ℕ) :
    quadL D x = D x.1 * (D x.2.1 * (D x.2.2.1 * D x.2.2.2)) := by
  obtain ⟨a, b, c, d⟩ := x
  unfold quadL
  simp only [PMF.bind_apply, PMF.pure_apply]
  rw [tsum_eq_single a fun a' ha => by simp [Ne.symm ha]]
  rw [tsum_eq_single b fun b' hb => by simp [Ne.symm hb]]
  rw [tsum_eq_single c fun c' hc => by simp [Ne.symm hc]]
  rw [tsum_eq_single d fun d' hd => by simp [Ne.symm hd]]
  simp

theorem uniformZ_lt {q a : ℕ} (hq : 1 ≤ q) (h : uniformZ q a ≠ 0) : a < q := by
  by_contra ha
  rw [uniformZ_apply hq, if_neg ha] at h
  exact h rfl

theorem uniformZ_le {q : ℕ} (hq : 1 ≤ q) (a : ℕ) : uniformZ q a ≤ (q : ℝ≥0∞)⁻¹ := by
  rw [uniformZ_apply hq]; split_ifs <;> simp

theorem quadL_lt {q : ℕ} (hq : 1 ≤ q) {x : ℕ × ℕ × ℕ × ℕ} (h : quadL (uniformZ q) x ≠ 0) :
    x.1 < q ∧ x.2.1 < q ∧ x.2.2.1 < q ∧ x.2.2.2 < q := by
  rw [quadL_apply] at h
  simp only [ne_eq, mul_eq_zero, not_or] at h
  exact ⟨uniformZ_lt hq h.1, uniformZ_lt hq h.2.1, uniformZ_lt hq h.2.2.1, uniformZ_lt hq h.2.2.2⟩

theorem quadL_le {q : ℕ} (hq : 1 ≤ q) (x : ℕ × ℕ × ℕ × ℕ) :
    quadL (uniformZ q) x ≤ (q : ℝ≥0∞)⁻¹ ^ 4 := by
  rw [quadL_apply]
  have := uniformZ_le hq
  calc _ ≤ (q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹)) := by gcongr <;> exact this _
    _ = _ := by ring

/-- A sum with at most one nonzero term, each at most `c`, is at most `c`. -/
theorem tsum_le_of_subsingleton {X : Type} (g : X → ℝ≥0∞) (c : ℝ≥0∞) (hg : ∀ x, g x ≤ c)
    (hu : ∀ x x', g x ≠ 0 → g x' ≠ 0 → x = x') : ∑' x, g x ≤ c := by
  by_cases h : ∃ x, g x ≠ 0
  · obtain ⟨x₀, h₀⟩ := h
    rw [tsum_eq_single x₀ fun x hx => by
      by_contra h'; exact hx (hu x x₀ h' h₀)]
    exact hg x₀
  · push_neg at h
    simp [h]

end CramerShoup

end Foundations
