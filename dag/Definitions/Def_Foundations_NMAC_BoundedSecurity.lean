import Definitions.Def_Foundations_NMAC_BoundedLaw
namespace Foundations.NMAC
open SigabaNeo Cslib Foundations.Cascade
open scoped ENNReal
section Adv

variable (secBits kappa n ell secBits' : ℕ) (fpad : List Bool)
  (F : List Bool → List Bool → List Bool)

theorem adv_leB (f : Impl PRF.sig) (hf : Computes (pFn secBits kappa n) f F)
    (hw : PRF.WellFormed (pFn secBits kappa n) f) (hpad : kappa + fpad.length = n)
    (impl : Impl PRF.sig) (himpl : IsNMAC (pFn secBits kappa n) ell secBits' fpad F impl)
    (t t1 t3 : ℕ) (hell : ell + 1 ≤ 2 ^ t1) (A B₁ B₂ B₃ : Machine 1) (hT : A.time ≤ 2 ^ t)
    (h1 : Red1Law secBits kappa n ell secBits' fpad F A B₁)
    (h2 : Red2LawB secBits kappa n ell secBits' t A B₂) (hT3 : B₂.time ≤ 2 ^ t3)
    (h3 : ReductionLaw (pFn secBits kappa n) (ell + 1) secBits' F t1 t3 B₂ B₃) :
    |outputsOne (VarPRF.vlExp (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits'))
        (pN secBits kappa n ell secBits')
        (PrefixFreePRF.realFun (pN secBits kappa n ell secBits') impl) A) -
      outputsOne (VarPRF.vlExp (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits'))
        (pN secBits kappa n ell secBits')
        (PrefixFreePRF.idealFun (pN secBits kappa n ell secBits')) A)| ≤
      |outputsOne (PRF.prfExp (pFn secBits kappa n) (PRF.realFun (pFn secBits kappa n) f) B₁) -
          outputsOne (PRF.prfExp (pFn secBits kappa n) (PRF.idealFun (pFn secBits kappa n)) B₁)| +
        (2 : ℝ) ^ t * 2 ^ t * (1 / 2 ^ kappa + 2 ^ t1 * 2 ^ t3 *
          |outputsOne (PRF.prfExp (pFn secBits kappa n) (PRF.realFun (pFn secBits kappa n) f) B₃) -
            outputsOne (PRF.prfExp (pFn secBits kappa n) (PRF.idealFun (pFn secBits kappa n)) B₃)|) := by
  have hF := length_of_computes (pFn secBits kappa n) f F hf hw rfl
  -- Game 0 and Game 1 through B₁
  have e0 : outputsOne (VarPRF.vlExp (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits'))
      (pN secBits kappa n ell secBits')
      (PrefixFreePRF.realFun (pN secBits kappa n ell secBits') impl) A) =
      outputsOne (PRF.prfExp (pFn secBits kappa n) (PRF.realFun (pFn secBits kappa n) f) B₁) := by
    rw [outputsOne_toReal_eq, outputsOne_toReal_eq,
      b1_real secBits kappa n ell secBits' fpad F f hf impl himpl A B₁ h1]
  set G1 := (((uniformWord kappa).bind fun k1 =>
        (A.runWith (colO (pN secBits kappa n ell secBits') (hashK n fpad F k1))
          (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits')) []).map Prod.fst) [true]).toReal
  have e1 : outputsOne (PRF.prfExp (pFn secBits kappa n) (PRF.idealFun (pFn secBits kappa n)) B₁) =
      G1 := by
    rw [outputsOne_toReal_eq, b1_ideal_eq secBits kappa n ell secBits' fpad F A B₁ h1]
  have e2 : outputsOne (VarPRF.vlExp (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits'))
      (pN secBits kappa n ell secBits')
      (PrefixFreePRF.idealFun (pN secBits kappa n ell secBits')) A) =
      ((game2 secBits kappa n ell secBits' A) [true]).toReal := by
    rw [outputsOne_toReal_eq]
    unfold VarPRF.vlExp PrefixFreePRF.idealFun game2 vlOut
    rw [PMF.pure_bind]
    rfl
  have hclose := game1_close secBits kappa n ell secBits' fpad F A
  -- the collision probability through B₂
  have hbad := bad_le secBits kappa n ell secBits' fpad F t hF hpad A hT
  set Bad := ∑' k1, uniformWord kappa k1 *
    (mu2 secBits kappa n ell secBits' A).toOuterMeasure {x | Coll (hashK n fpad F k1) x.2}
  set C2 := ((uniformWord kappa).bind fun k1 =>
    colLaw secBits kappa n ell secBits' t A (fun xs => PMF.pure (cascade F k1 xs))) [true]
  have hC2 : C2.toReal = outputsOne (PrefixFreePRF.pfExp (p2 secBits kappa n ell secBits')
      (casLaw kappa F) B₂) := by
    rw [outputsOne_toReal_eq, b2_realB secBits kappa n ell secBits' F t A B₂ hF h2]
  have hI2 := b2_ideal_leB secBits kappa n ell secBits' t A B₂ h2
  have hadv3 := adv_eq_gen secBits kappa n (ell + 1) secBits' t1 t3 F f hell hf hF (casLaw kappa F)
    B₂ B₃ (casLaw_eq_hyb0 (pFn secBits kappa n) (ell + 1) secBits' F B₂) hT3 h3
  -- to reals
  have hBad : Bad.toReal ≤ (2 : ℝ) ^ t * 2 ^ t * C2.toReal := by
    have hfin : (2 : ℝ≥0∞) ^ t * 2 ^ t * C2 ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)) (PMF.apply_ne_top _ _)
    have := ENNReal.toReal_mono hfin hbad
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow] at this
    simpa using this
  have hI2r : outputsOne (PrefixFreePRF.pfExp (p2 secBits kappa n ell secBits')
      (PrefixFreePRF.idealFun (p2 secBits kappa n ell secBits')) B₂) ≤ 1 / 2 ^ kappa := by
    rw [outputsOne_toReal_eq]
    have := ENNReal.toReal_mono (by simp) hI2
    simpa [ENNReal.toReal_div, ENNReal.toReal_pow] using this
  rw [e0, e2]
  have hcl' : |G1 - ((game2 secBits kappa n ell secBits' A) [true]).toReal| ≤ Bad.toReal := hclose
  rw [hC2] at hBad
  set y := outputsOne (PRF.prfExp (pFn secBits kappa n) (PRF.realFun (pFn secBits kappa n) f) B₃) -
    outputsOne (PRF.prfExp (pFn secBits kappa n) (PRF.idealFun (pFn secBits kappa n)) B₃)
  have hy : outputsOne (PrefixFreePRF.pfExp (p2 secBits kappa n ell secBits') (casLaw kappa F) B₂) ≤
      1 / 2 ^ kappa + 2 ^ t1 * 2 ^ t3 * |y| := by
    have : outputsOne (PrefixFreePRF.pfExp (p2 secBits kappa n ell secBits') (casLaw kappa F) B₂) =
        outputsOne (PrefixFreePRF.pfExp (p2 secBits kappa n ell secBits')
          (PrefixFreePRF.idealFun (p2 secBits kappa n ell secBits')) B₂) + 2 ^ t1 * 2 ^ t3 * y := by
      rw [← hadv3]; ring
    rw [this]
    have := le_abs_self y
    have h0 : (0 : ℝ) ≤ 2 ^ t1 * 2 ^ t3 := by positivity
    nlinarith
  have hT2 : (0 : ℝ) ≤ 2 ^ t * 2 ^ t := by positivity
  have h4 := abs_sub_le (outputsOne (PRF.prfExp (pFn secBits kappa n) (PRF.realFun (pFn secBits kappa n) f) B₁))
    (outputsOne (PRF.prfExp (pFn secBits kappa n) (PRF.idealFun (pFn secBits kappa n)) B₁))
    ((game2 secBits kappa n ell secBits' A) [true]).toReal
  have hcl2 : |outputsOne (PRF.prfExp (pFn secBits kappa n) (PRF.idealFun (pFn secBits kappa n)) B₁) -
      ((game2 secBits kappa n ell secBits' A) [true]).toReal| ≤ Bad.toReal := by
    rw [e1]; exact hcl'
  have hm := mul_le_mul_of_nonneg_left hy hT2
  linarith

end Adv

theorem secure_of_reductionLawsB (secBits kappa n ell secBits' t1 e R : ℕ) (fpad : List Bool)
    (F : List Bool → List Bool → List Bool) (f : Impl PRF.sig)
    (hf : Computes (pFn secBits kappa n) f F) (hw : PRF.WellFormed (pFn secBits kappa n) f)
    (hpad : kappa + fpad.length = n) (hsec : PRF.Secure (pFn secBits kappa n) f)
    (impl : Impl PRF.sig) (himpl : IsNMAC (pFn secBits kappa n) ell secBits' fpad F impl)
    (hell : ell + 1 ≤ 2 ^ t1)
    (hred : ∀ A : Machine 1, ∃ B₁ B₂ : Machine 1,
      Red1Law secBits kappa n ell secBits' fpad F A B₁ ∧
      Red2LawB secBits kappa n ell secBits' (Nat.log 2 A.time + 1) A B₂ ∧
      B₁.cost ≤ R * A.cost ^ e ∧ B₂.cost ≤ R * A.cost ^ e)
    (hred3 : ∀ B₂ : Machine 1, ∃ B₃ : Machine 1,
      ReductionLaw (pFn secBits kappa n) (ell + 1) secBits' F t1 (Nat.log 2 B₂.time + 1) B₂ B₃ ∧
        B₃.cost ≤ R * B₂.cost ^ e)
    (hR : 1 ≤ R)
    (hpar : 2 ^ ((e * e + 2 * e + 4) * secBits' + 2 * t1 + 10) * R ^ (e + 3) ≤ 2 ^ secBits)
    (hk : 2 ^ (2 * secBits' + 4) ≤ 2 ^ kappa) :
    VarPRF.Secure (pN secBits kappa n ell secBits') impl := by
  intro A
  unfold IndistBits
  obtain ⟨h0, h1⟩ := GGM.outputsOne_mem01 (VarPRF.vlExp
    (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits')) (pN secBits kappa n ell secBits')
    (PrefixFreePRF.realFun (pN secBits kappa n ell secBits') impl) A)
  obtain ⟨h2, h3⟩ := GGM.outputsOne_mem01 (VarPRF.vlExp
    (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits')) (pN secBits kappa n ell secBits')
    (PrefixFreePRF.idealFun (pN secBits kappa n ell secBits')) A)
  have hsq := GGM.sq_sub_le_one h0 h1 h2 h3
  by_cases hbig : 2 ^ secBits' ≤ A.cost
  · have : (2 : ℝ) ^ secBits' ≤ A.cost := by exact_mod_cast hbig
    have hp : (0 : ℝ) ≤ 2 ^ secBits' := by positivity
    calc (2 : ℝ) ^ secBits' * _ ≤ 2 ^ secBits' * 1 := mul_le_mul_of_nonneg_left hsq hp
      _ ≤ A.cost := by linarith
  push_neg at hbig
  obtain ⟨B₁, B₂, r1, r2, c1, c2⟩ := hred A
  obtain ⟨B₃, r3, c3⟩ := hred3 B₂
  have hc1 := A.one_le_cost
  obtain ⟨hT, ht⟩ := GGM.log_bounds A.time A.cost hc1 (Nat.le_add_right _ _)
  obtain ⟨hT3, ht3⟩ := GGM.log_bounds B₂.time B₂.cost B₂.one_le_cost (Nat.le_add_right _ _)
  have hadv := adv_leB secBits kappa n ell secBits' fpad F f hf hw hpad impl himpl
    (Nat.log 2 A.time + 1) t1 (Nat.log 2 B₂.time + 1) hell A B₁ B₂ B₃ hT r1 r2 hT3 r3
  have hx := hsec B₁
  have hy := hsec B₃
  unfold IndistBits at hx hy
  refine nmac_bits (secBits := secBits) (kappa := kappa) (t1 := t1) (e := e) (R := R) hc1
    (by exact_mod_cast hbig) (by positivity) (by exact_mod_cast ht) (by positivity) ?_ hadv
    (hx.trans (by exact_mod_cast c1)) (hy.trans ?_) hR hpar hk
  · have : (2 : ℝ) ^ (Nat.log 2 B₂.time + 1) ≤ 2 * B₂.cost := by exact_mod_cast ht3
    have h' : (B₂.cost : ℝ) ≤ R * (A.cost : ℝ) ^ e := by exact_mod_cast c2
    linarith
  · have h' : (B₂.cost : ℝ) ≤ R * (A.cost : ℝ) ^ e := by exact_mod_cast c2
    have h3' : (B₃.cost : ℝ) ≤ R * (B₂.cost : ℝ) ^ e := by exact_mod_cast c3
    calc (B₃.cost : ℝ) ≤ R * (B₂.cost : ℝ) ^ e := h3'
      _ ≤ R * (R * (A.cost : ℝ) ^ e) ^ e := by gcongr
      _ = (R : ℝ) ^ (e + 1) * (A.cost : ℝ) ^ (e * e) := by rw [mul_pow, ← pow_mul]; ring

theorem secure_uniform_ofB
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
        Red2LawB secBits kappa n ell secBits' (Nat.log 2 A.time + 1) A B₂ ∧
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
  refine secure_of_reductionLawsB secBits kappa n ell secBits' t1 E R fpad F' f hf hw hpad hsec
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
