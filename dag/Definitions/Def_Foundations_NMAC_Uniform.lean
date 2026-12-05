import Definitions.Def_Foundations_NMAC_Law

/-!
# NMAC (Boneh–Shoup Theorem 6.7) with uniform constants, from machines and reductions

Boneh–Shoup (v0.6), Theorem 6.7 (p. 233). `secure_uniform_of` assembles

* a machine of NMAC (the form of the open node `Foundations.NMAC.impl_exists_uniform`),
* the reductions `B₁` (`Red1Law`) and `B₂` (`Red2Law`) of polynomial cost (the form of the open
  node `Foundations.NMAC.reductions_exist_uniform`), and
* the reductions `B₃` of the cascade on `X^{≤ℓ+1}` (the form of the open node
  `Foundations.Cascade.reduction_exists`),

with the law-level theorem `NMAC.secure_of_reductionLaws` into the statement of the node
`Foundations.NMAC.secure_uniform`: constants `C, e_I, c, e, a` chosen before every parameter, and
security with `λ'` bits under

  `2^{a λ'} · c · ((λ + λ' + κ + n + ℓ + 1) · cost F)^e ≤ 2^λ`  and  `2^{a λ'} ≤ 2^κ`.

The case `λ' = 0` is trivial (`secure_zero`); for `λ' ≥ 1`, `2^{2λ' + 4} ≤ 2^{6 λ'} ≤ 2^{a λ'}`,
and `2^{a λ'} ≤ 2^κ` forces `κ ≥ 1`, hence `n ≥ 1` (the reductions are only required for `n ≥ 1`:
the collision finder needs a block that separates two inputs).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Foundations.NMAC

open SigabaNeo Foundations.Cascade

/-- Every implementation is secure with `0` bits on `X^{≤ℓ}`. -/
theorem secure_zero (p : PrefixFreePRF.Params) (hp : p.secBits = 0) (impl : Impl PRF.sig) :
    VarPRF.Secure p impl := by
  intro A
  unfold IndistBits
  rw [hp, pow_zero, one_mul]
  obtain ⟨h0, h1⟩ := GGM.outputsOne_mem01 (VarPRF.vlExp (PrefixFreePRF.paramsWord p) p
    (PrefixFreePRF.realFun p impl) A)
  obtain ⟨h2, h3⟩ := GGM.outputsOne_mem01 (VarPRF.vlExp (PrefixFreePRF.paramsWord p) p
    (PrefixFreePRF.idealFun p) A)
  have := GGM.sq_sub_le_one h0 h1 h2 h3
  have hc : (1 : ℝ) ≤ A.cost := by exact_mod_cast A.one_le_cost
  linarith

/-- Raising a cost bound to a larger base and exponent. -/
theorem cost_raise {c d b b' x e E : ℕ} (hb : 1 ≤ b) (hbb : b ≤ b') (hx : 1 ≤ x) (heE : e ≤ E) :
    c * (b * x) ^ e ≤ (c + d) * b' ^ E * x ^ E := by
  rw [mul_pow, ← mul_assoc]
  have h1 : b ^ e ≤ b' ^ E := (Nat.pow_le_pow_left hbb e).trans
    (Nat.pow_le_pow_right (by omega) heE)
  have h2 : x ^ e ≤ x ^ E := Nat.pow_le_pow_right hx heE
  have h3 : c ≤ c + d := Nat.le_add_right _ _
  calc c * b ^ e * x ^ e ≤ (c + d) * b' ^ E * x ^ E := by gcongr

/-- **Theorem 6.7 with uniform constants**, given the machine of NMAC and the reductions. -/
theorem secure_uniform_of
    (hI : ∃ C e : ℕ, ∀ (kappa n ell secBits secBits' : ℕ) (fpad : List Bool)
      (f : Impl PRF.sig) (F' : List Bool → List Bool → List Bool),
      kappa + fpad.length = n →
      Computes (prfP secBits kappa n) f F' → PRF.WellFormed (prfP secBits kappa n) f →
      ∃ impl : Impl PRF.sig, IsNMAC (prfP secBits kappa n) ell secBits' fpad F' impl ∧
        PRF.cost impl ≤ C * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f) ^ e)
    (hR : ∃ c e : ℕ, ∀ (kappa n ell secBits secBits' : ℕ) (fpad : List Bool)
      (f : Impl PRF.sig) (F' : List Bool → List Bool → List Bool),
      kappa + fpad.length = n → 1 ≤ n →
      Computes (prfP secBits kappa n) f F' → PRF.WellFormed (prfP secBits kappa n) f →
      ∀ A : Machine 1, ∃ B₁ B₂ : Machine 1,
        Red1Law secBits kappa n ell secBits' fpad F' A B₁ ∧
        Red2Law secBits kappa n ell secBits' (Nat.log 2 A.time + 1) A B₂ ∧
        B₁.cost ≤ c * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f * A.cost) ^ e ∧
        B₂.cost ≤ c * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f * A.cost) ^ e)
    (hC : ∃ c e : ℕ, ∀ (kappa n ell secBits secBits' t1 : ℕ) (f : Impl PRF.sig)
      (F' : List Bool → List Bool → List Bool),
      Computes (prfP secBits kappa n) f F' → PRF.WellFormed (prfP secBits kappa n) f →
      ∀ A : Machine 1, ∃ B : Machine 1,
        Cascade.ReductionLaw (prfP secBits kappa n) ell secBits' F' t1 (Nat.log 2 A.time + 1) A B ∧
          B.cost ≤ c * ((secBits + secBits' + kappa + n + ell + t1 + 1) * PRF.cost f * A.cost) ^ e) :
    ∃ C eI c e a : ℕ, ∀ (kappa n ell secBits secBits' : ℕ) (fpad : List Bool)
      (f : Impl PRF.sig) (F' : List Bool → List Bool → List Bool),
      kappa + fpad.length = n →
      Computes (prfP secBits kappa n) f F' → PRF.WellFormed (prfP secBits kappa n) f →
      ∃ impl : Impl PRF.sig, IsNMAC (prfP secBits kappa n) ell secBits' fpad F' impl ∧
        PRF.cost impl ≤ C * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f) ^ eI ∧
        (PRF.Secure (prfP secBits kappa n) f →
          2 ^ (a * secBits') * (c * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f) ^ e) ≤
            2 ^ secBits →
          2 ^ (a * secBits') ≤ 2 ^ kappa →
          VarPRF.Secure (nmacParams (prfP secBits kappa n) ell secBits') impl) := by
  obtain ⟨CI, eI, hI⟩ := hI
  obtain ⟨c1, e1, hR⟩ := hR
  obtain ⟨cC, eC, hC⟩ := hC
  set E := e1 + eC
  refine ⟨CI, eI, 2 ^ 12 * (c1 + cC + 1) ^ (E + 3) * 4 ^ (E * (E + 3)), E * (E + 3) + 2,
    E * E + 2 * E + 6, fun kappa n ell secBits secBits' fpad f F' hpad hf hw => ?_⟩
  obtain ⟨impl, h1, h2⟩ := hI kappa n ell secBits secBits' fpad f F' hpad hf hw
  refine ⟨impl, h1, h2, fun hsec hpar hk => ?_⟩
  by_cases h0 : secBits' = 0
  · exact secure_zero _ h0 impl
  have hn : 1 ≤ n := by
    by_contra hn
    have hk0 : kappa = 0 := by omega
    rw [hk0, pow_zero] at hk
    have : 1 ≤ (E * E + 2 * E + 6) * secBits' := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have := Nat.one_lt_two_pow_iff.mpr (by omega : (E * E + 2 * E + 6) * secBits' ≠ 0)
    omega
  set S := secBits + secBits' + kappa + n + ell + 1 with hSdef
  set cf := PRF.cost f
  have hcf : 1 ≤ cf := one_le_prfCost f
  obtain ⟨hell, ht1⟩ := GGM.log_bounds (ell + 1) (ell + 1) (by omega) le_rfl
  have hlog : Nat.log 2 (ell + 1) ≤ ell + 1 :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_log_le_self 2 (by omega))
  set t1 := Nat.log 2 (ell + 1) + 1 with ht1def
  have ht1b : t1 ≤ ell + 2 := by omega
  set P' := secBits + secBits' + kappa + n + 3 * ell + 4 with hPdef
  set R := (c1 + cC + 1) * (P' * cf) ^ E
  have hP1 : 1 ≤ P' * cf := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hS1 : 1 ≤ S * cf := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine secure_of_reductionLaws secBits kappa n ell secBits' t1 E R fpad F' f hf hw hpad hsec
    impl h1 hell (fun A => ?_) (fun B₂ => ?_) ?_ ?_ ?_
  · obtain ⟨B₁, B₂, r1, r2, c1', c2'⟩ := hR kappa n ell secBits secBits' fpad f F' hpad hn hf hw A
    have hb : 1 ≤ S * cf := hS1
    have hbb : S * cf ≤ P' * cf := Nat.mul_le_mul_right _ (by omega)
    have := cost_raise (c := c1) (d := cC + 1) (x := A.cost) (e := e1) (E := E) hb hbb
      A.one_le_cost (by omega)
    rw [← add_assoc] at this
    refine ⟨B₁, B₂, r1, r2, ?_, ?_⟩
    · calc B₁.cost ≤ c1 * (S * cf * A.cost) ^ e1 := c1'
        _ ≤ R * A.cost ^ E := this
    · calc B₂.cost ≤ c1 * (S * cf * A.cost) ^ e1 := c2'
        _ ≤ R * A.cost ^ E := this
  · obtain ⟨B₃, r3, c3⟩ := hC kappa n (ell + 1) secBits secBits' t1 f F' hf hw B₂
    refine ⟨B₃, r3, c3.trans ?_⟩
    have hb : 1 ≤ (secBits + secBits' + kappa + n + (ell + 1) + t1 + 1) * cf :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hbb : (secBits + secBits' + kappa + n + (ell + 1) + t1 + 1) * cf ≤ P' * cf :=
      Nat.mul_le_mul_right _ (by omega)
    have := cost_raise (c := cC) (d := c1 + 1) (x := B₂.cost) (e := eC) (E := E) hb hbb
      B₂.one_le_cost (by omega)
    calc cC * ((secBits + secBits' + kappa + n + (ell + 1) + t1 + 1) * cf * B₂.cost) ^ eC
        ≤ (cC + (c1 + 1)) * (P' * cf) ^ E * B₂.cost ^ E := this
      _ = R * B₂.cost ^ E := by rw [show cC + (c1 + 1) = c1 + cC + 1 by ring]
  · have : 1 ≤ (P' * cf) ^ E := Nat.one_le_pow _ _ (by omega)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · -- the condition on `λ`
    have hP' : P' ≤ 4 * S := by omega
    have h2t : 2 ^ (2 * t1) ≤ 4 * S ^ 2 := by
      rw [pow_mul']
      have : 2 ^ t1 ≤ 2 * S := by omega
      calc (2 ^ t1) ^ 2 ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left this 2
        _ = 4 * S ^ 2 := by ring
    have hS2 : S ^ 2 ≤ (S * cf) ^ 2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hcf) 2
    have hA : 2 ^ ((E * E + 2 * E + 4) * secBits') ≤ 2 ^ ((E * E + 2 * E + 6) * secBits') :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
    have hB : 2 ^ (2 * t1) ≤ 4 * (S * cf) ^ 2 := h2t.trans (Nat.mul_le_mul_left _ hS2)
    have hD : (P' * cf) ^ (E * (E + 3)) ≤ 4 ^ (E * (E + 3)) * (S * cf) ^ (E * (E + 3)) := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) _
    calc 2 ^ ((E * E + 2 * E + 4) * secBits' + 2 * t1 + 10) * R ^ (E + 3)
        = 2 ^ ((E * E + 2 * E + 4) * secBits') * 2 ^ (2 * t1) * 2 ^ 10 *
            ((c1 + cC + 1) ^ (E + 3) * (P' * cf) ^ (E * (E + 3))) := by
          rw [pow_add, pow_add, mul_pow, ← pow_mul]
      _ ≤ 2 ^ ((E * E + 2 * E + 6) * secBits') * (4 * (S * cf) ^ 2) * 2 ^ 10 *
            ((c1 + cC + 1) ^ (E + 3) * (4 ^ (E * (E + 3)) * (S * cf) ^ (E * (E + 3)))) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA hB) le_rfl)
            (Nat.mul_le_mul le_rfl hD)
      _ = 2 ^ ((E * E + 2 * E + 6) * secBits') *
            (2 ^ 12 * (c1 + cC + 1) ^ (E + 3) * 4 ^ (E * (E + 3)) *
              (S * cf) ^ (E * (E + 3) + 2)) := by
          ring
      _ ≤ 2 ^ secBits := hpar
  · calc 2 ^ (2 * secBits' + 4) ≤ 2 ^ ((E * E + 2 * E + 6) * secBits') :=
          Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.one_le_iff_ne_zero.mpr h0])
      _ ≤ 2 ^ kappa := hk

end Foundations.NMAC
