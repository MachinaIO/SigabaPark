import Definitions.Def_Foundations_Impl_HMAC_Secure

/-!
# The two-key nest and HMAC: security in bits for reductions of polynomial cost

Boneh–Shoup (v0.6), Section 8.7. `Def_Foundations_Impl_HMAC_Secure` proves the hybrid arguments
(`nest_adv_eq`, `hmac_adv_eq`) and the bound in bits for reductions of cost linear in the
adversary's. Machines that simulate a challenger for `A` have a cost polynomial in `cost A`; this
file states the bound for reductions with `cost B ≤ F · (cost A)^e`:

* `nest_secure_of_poly`: the nest has `λ'` bits when `htop` has `λ_t` bits, NMAC_hbot has `λ_N`
  bits and `2^{(e + 1) λ' + 4} · F ≤ 2^{λ_t}`, `2^{(e + 1) λ' + 4} · F ≤ 2^{λ_N}`;
* `hmac_secure_of_poly`: the same for HMAC with the key derivation PRG (`λ_g` bits).

(An adversary of cost `c ≥ 2^{λ'}` satisfies the bound since its advantage is at most `1`; for
`c < 2^{λ'}`, `F c^e ≤ F 2^{e λ'} c`, the linear case with `R = F 2^{e λ'}`.)

Also: the machines with the laws of the nest and of HMAC are well formed (`wellFormed_of_isNest`,
`wellFormed_of_isHMAC`), and the length hypothesis of the theorems follows from a well-formed
`hbot` (`hlen_of_bot`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Foundations.HMAC

open SigabaNeo Cslib
open scoped ENNReal

variable (s : Setting)

theorem outputsOne_le_one {σ : Type} (r : PMF (List Bool × σ)) : outputsOne r ≤ 1 := by
  rw [outputsOne_eq]
  have h := ENNReal.toReal_mono ENNReal.one_ne_top ((r.map Prod.fst).coe_le_one [true])
  simpa using h

theorem outputsOne_nonneg {σ : Type} (r : PMF (List Bool × σ)) : 0 ≤ outputsOne r := by
  rw [outputsOne_eq]; exact ENNReal.toReal_nonneg

/-- An advantage of at most `1` gives `λ` bits against every cost `c ≥ 2^λ`. -/
theorem bits_big {lam c : ℕ} {p0 p1 : ℝ} (h0 : 0 ≤ p0) (h0' : p0 ≤ 1) (h1 : 0 ≤ p1) (h1' : p1 ≤ 1)
    (hc : 2 ^ lam ≤ c) : (2 : ℝ) ^ lam * (p0 - p1) ^ 2 ≤ c := by
  have hsq : (p0 - p1) ^ 2 ≤ 1 := by nlinarith
  have hc' : (2 : ℝ) ^ lam ≤ c := by exact_mod_cast hc
  have : (0 : ℝ) < 2 ^ lam := by positivity
  nlinarith

/-- For `c < 2^λ` (and `c ≥ 1`): `F c^e ≤ (F 2^{e λ}) c`. -/
theorem pow_le_lin {lam c e F : ℕ} (hc1 : 1 ≤ c) (hc : c < 2 ^ lam) :
    F * c ^ e ≤ (F * 2 ^ (e * lam)) * c := by
  have : c ^ e ≤ 2 ^ (e * lam) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hc.le e
  calc F * c ^ e ≤ F * 2 ^ (e * lam) := Nat.mul_le_mul_left _ this
    _ ≤ F * 2 ^ (e * lam) * c := Nat.le_mul_of_pos_right _ hc1

theorem par_lin {lam e F l : ℕ} (h : 2 ^ ((e + 1) * lam + 4) * F ≤ 2 ^ l) :
    2 ^ (lam + 4) * (F * 2 ^ (e * lam)) ≤ 2 ^ l := by
  calc 2 ^ (lam + 4) * (F * 2 ^ (e * lam)) = 2 ^ ((e + 1) * lam + 4) * F := by
        rw [show (e + 1) * lam + 4 = (lam + 4) + e * lam by ring, pow_add]; ring
    _ ≤ _ := h

/-- **The two-key nest is a secure PRF on `X^{≤ℓ}`, for reductions of polynomial cost.** -/
theorem nest_secure_of_poly (secBits secBits' secBitsN F e : ℕ)
    (hf : List Bool → List Bool → List Bool) (ht implN impl : Impl PRF.sig)
    (hT : IsTop s secBits hf ht)
    (hN : NMAC.IsNMAC (botParams s 0) s.maxBlocks secBitsN s.fpad hf implN)
    (hI : IsNest s secBits' hf impl)
    (hlen : ∀ a, a.length = s.blockLen → (hf s.iv a).length = s.chainLen)
    (hred : ∀ A : Machine 1, ∃ B₁ B₂ B₃ : Machine 1,
      TopRed1 s secBits (PrefixFreePRF.paramsWord (nestParams s secBits')) hf A B₁ ∧
      TopRed2 s secBits (PrefixFreePRF.paramsWord (nestParams s secBits')) hf A B₂ ∧
      NmacRed (nmacBotParams s 0 secBitsN) (PrefixFreePRF.paramsWord (nestParams s secBits')) A B₃ ∧
      B₁.cost ≤ F * A.cost ^ e ∧ B₂.cost ≤ F * A.cost ^ e ∧ B₃.cost ≤ F * A.cost ^ e)
    (hsecT : PRF.Secure (topParams s secBits) ht)
    (hsecN : VarPRF.Secure (nmacBotParams s 0 secBitsN) implN)
    (hpT : 2 ^ ((e + 1) * secBits' + 4) * F ≤ 2 ^ secBits)
    (hpN : 2 ^ ((e + 1) * secBits' + 4) * F ≤ 2 ^ secBitsN) :
    VarPRF.Secure (nestParams s secBits') impl := by
  intro A
  unfold IndistBits
  by_cases hbig : 2 ^ secBits' ≤ A.cost
  · exact bits_big (outputsOne_nonneg _) (outputsOne_le_one _) (outputsOne_nonneg _)
      (outputsOne_le_one _) hbig
  push Not at hbig
  obtain ⟨B₁, B₂, B₃, h1, h2, h3, c1, c2, c3⟩ := hred A
  have hl := pow_le_lin (F := F) (e := e) (Machine.one_le_cost A) hbig
  have e' := nest_adv_eq s secBits secBits' secBitsN hf ht implN impl hT hN hI hlen A B₁ B₂ B₃ h1 h2 h3
  have s1 := hsecT B₁
  have s2 := hsecT B₂
  have s3 := hsecN B₃
  unfold IndistBits at s1 s2 s3
  refine bits3 (R := F * 2 ^ (e * secBits')) e' (s1.trans ?_) (s2.trans ?_) (s3.trans ?_)
    (par_lin hpT) (par_lin hpT) (par_lin hpN)
  all_goals exact_mod_cast (le_trans (by assumption) hl)

/-- **HMAC is a secure PRF on `X^{≤ℓ}`, for reductions of polynomial cost.** -/
theorem hmac_secure_of_poly (secBits secBits' secBitsN F e : ℕ)
    (hf : List Bool → List Bool → List Bool) (g : Impl PRG.sig) (implN impl : Impl PRF.sig)
    (hK : IsKD s secBits hf g)
    (hN : NMAC.IsNMAC (botParams s 0) s.maxBlocks secBitsN s.fpad hf implN)
    (hI : IsHMAC s secBits' hf impl)
    (hip : s.ipad.length = s.blockLen) (hop : s.opad.length = s.blockLen)
    (hlen : ∀ a, a.length = s.blockLen → (hf s.iv a).length = s.chainLen)
    (hred : ∀ A : Machine 1, ∃ (B : Machine) (B₃ : Machine 1),
      KdRed s secBits (PrefixFreePRF.paramsWord (hmacParams s secBits')) hf A B ∧
      NmacRed (nmacBotParams s 0 secBitsN) (PrefixFreePRF.paramsWord (hmacParams s secBits')) A B₃ ∧
      B.cost ≤ F * A.cost ^ e ∧ B₃.cost ≤ F * A.cost ^ e)
    (hsecK : PRG.Secure (kdParams s secBits) g)
    (hsecN : VarPRF.Secure (nmacBotParams s 0 secBitsN) implN)
    (hpK : 2 ^ ((e + 1) * secBits' + 4) * F ≤ 2 ^ secBits)
    (hpN : 2 ^ ((e + 1) * secBits' + 4) * F ≤ 2 ^ secBitsN) :
    VarPRF.Secure (hmacParams s secBits') impl := by
  intro A
  unfold IndistBits
  by_cases hbig : 2 ^ secBits' ≤ A.cost
  · exact bits_big (outputsOne_nonneg _) (outputsOne_le_one _) (outputsOne_nonneg _)
      (outputsOne_le_one _) hbig
  push Not at hbig
  obtain ⟨B, B₃, h1, h3, c1, c3⟩ := hred A
  have hl := pow_le_lin (F := F) (e := e) (Machine.one_le_cost A) hbig
  have e' := hmac_adv_eq s secBits secBits' secBitsN hf g implN impl hK hN hI hip hop hlen A B B₃ h1 h3
  have s1 := hsecK B
  have s3 := hsecN B₃
  unfold IndistBits at s1 s3
  have z : (2 : ℝ) ^ secBits * (0 : ℝ) ^ 2 ≤ ((F * 2 ^ (e * secBits') : ℕ) : ℝ) * A.cost := by
    rw [zero_pow two_ne_zero, mul_zero]; positivity
  refine bits3 (R := F * 2 ^ (e * secBits')) (x2 := 0) (by rw [e']; ring) (s1.trans ?_) z
    (s3.trans ?_) (par_lin hpK) (par_lin hpK) (par_lin hpN)
  all_goals exact_mod_cast (le_trans (by assumption) hl)

/-! ### Well-formedness and lengths -/

/-- A well-formed `hbot` maps `{0,1}^c × {0,1}^b` into `{0,1}^c`; in particular `h(IV, a)` has
`c` bits. -/
theorem hlen_of_bot (secBits : ℕ) (hf : List Bool → List Bool → List Bool) (hb : Impl PRF.sig)
    (hB : IsBot s secBits hf hb) (hw : PRF.WellFormed (botParams s secBits) hb) :
    ∀ t a, t.length = s.chainLen → a.length = s.blockLen → (hf t a).length = s.chainLen := by
  intro t a ht ha
  exact hw t a ht ha _ (by rw [hB t a ht ha]; exact (PMF.mem_support_pure_iff _ _).mpr rfl)

/-- A machine with the laws of the two-key nest is well formed. -/
theorem wellFormed_of_isNest (secBits' : ℕ) (hf : List Bool → List Bool → List Bool)
    (hiv : s.iv.length = s.chainLen) (hpad : s.chainLen + s.fpad.length = s.blockLen)
    (hl : ∀ t a, t.length = s.chainLen → a.length = s.blockLen → (hf t a).length = s.chainLen)
    (impl : Impl PRF.sig) (hI : IsNest s secBits' hf impl) :
    PrefixFreePRF.WellFormed (nestParams s secBits') impl := by
  intro k xs hk hxs y hy
  have hk' : k.length = s.blockLen + s.blockLen := hk
  rw [hI k xs hk' hxs, PMF.mem_support_pure_iff] at hy
  rw [hy]
  have h1 : (k.take s.blockLen).length = s.blockLen := by simp [hk']
  have h2 : (k.drop s.blockLen).length = s.blockLen := by simp [hk']
  have hc := NMAC.length_cascade hf s.chainLen s.blockLen hl (k.take s.blockLen :: xs) s.iv hiv
    (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h1
      · exact hxs.2 a ha)
  unfold nestFun
  simp only [NMAC.cascade_cons, NMAC.cascade_nil] at hc ⊢
  exact hl _ _ (hl _ _ hiv h2) (by rw [List.length_append, hc, hpad])

/-- A machine with the laws of HMAC is well formed. -/
theorem wellFormed_of_isHMAC (secBits' : ℕ) (hf : List Bool → List Bool → List Bool)
    (hiv : s.iv.length = s.chainLen) (hpad : s.chainLen + s.fpad.length = s.blockLen)
    (hip : s.ipad.length = s.blockLen) (hop : s.opad.length = s.blockLen)
    (hl : ∀ t a, t.length = s.chainLen → a.length = s.blockLen → (hf t a).length = s.chainLen)
    (impl : Impl PRF.sig) (hI : IsHMAC s secBits' hf impl) :
    PrefixFreePRF.WellFormed (hmacParams s secBits') impl := by
  intro k xs hk hxs y hy
  have hk' : k.length = s.blockLen := hk
  rw [hI k xs hk' hxs, PMF.mem_support_pure_iff] at hy
  rw [hy]
  have h1 := length_xorW s k s.ipad hk' hip
  have h2 := length_xorW s k s.opad hk' hop
  have hc := NMAC.length_cascade hf s.chainLen s.blockLen hl (xorW k s.ipad :: xs) s.iv hiv
    (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h1
      · exact hxs.2 a ha)
  unfold hmacFun nestFun
  rw [List.take_left' h1, List.drop_left' h1]
  simp only [NMAC.cascade_cons, NMAC.cascade_nil] at hc ⊢
  exact hl _ _ (hl _ _ hiv h2) (by rw [List.length_append, hc, hpad])

end Foundations.HMAC
