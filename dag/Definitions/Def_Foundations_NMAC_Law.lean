import Definitions.Def_Foundations_NMAC_Pairs
import Definitions.Def_Foundations_Cascade_Final

/-!
# NMAC is a secure PRF on `X^{≤ℓ}` (Boneh–Shoup Theorem 6.7), at the level of laws

Boneh–Shoup (v0.6), Theorem 6.7 (p. 233), via Theorem 6.5 (encrypted PRF, proved by PRF(UHF)
composition in Section 7.3.1) and Theorem 6.4 (the cascade). For an adversary `A` with
`A.time ≤ 2^t`, a PRF adversary `B₁` with `Red1Law`, a prefix-free adversary `B₂` of the cascade
on `X^{≤ℓ+1}` with `Red2Law`, and a PRF adversary `B₃` with the law `Cascade.ReductionLaw` for
`B₂` (`ℓ + 1 ≤ 2^{t₁}`, `B₂.time ≤ 2^{t₃}`):

  `|PRFadv[A, NMAC]| ≤ |PRFadv[B₁, F]| + 2^{2t} · (2^{−κ} + 2^{t₁} 2^{t₃} |PRFadv[B₃, F]|)`

(`adv_le`; the book's `Q(ℓ + 1) PRFadv[B₁', F] + PRFadv[B₂', F] + Q²/2|K|`, with the query
count `Q` and the loss of the collision finder `B₂` bounded by `2^t ≤ 2 · cost A`).

`secure_of_reductionLaws` turns this into bits: if `F` has `λ` bits, the reductions cost
`cost B₁, cost B₂ ≤ R · (cost A)^e` and `cost B₃ ≤ R · (cost B₂)^e`, and

  `2^{(e² + 2e + 4) λ' + 2 t₁ + 10} · R^{e+3} ≤ 2^λ`,   `2^{2λ' + 4} ≤ 2^κ`,

then NMAC is a secure PRF on `X^{≤ℓ}` with `λ'` bits.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.NMAC

open SigabaNeo Cslib Foundations.Cascade
open scoped ENNReal

/-- Hybrid `0` of the cascade is Experiment 0 with the law `casLaw` of the cascade's answers. -/
theorem casLaw_eq_hyb0 (pF : PRF.Params) (L secBits'' : ℕ) (F : List Bool → List Bool → List Bool)
    (A : Machine 1) :
    (PrefixFreePRF.pfExp (cascadeParams pF L secBits'') (casLaw pF.keyLen F) A).map Prod.fst =
      hyb pF L secBits'' F A 0 := by
  unfold hyb
  rw [nodeOut_eq_eager (m := 0) (t := 0) (ans := ansK pF F 0) (p := cp pF L secBits'')
    (hm := le_rfl)]
  unfold eagerOut PrefixFreePRF.pfExp casLaw
  rw [PMF.map_bind, PMF.bind_map]
  have e : Probability.PMF.uniformOfFintype
      ((Fin 0 → Fin (cp pF L secBits'').blockLen → Bool) → Fin pF.keyLen → Bool) =
      (Probability.PMF.uniformOfFintype (Fin pF.keyLen → Bool)).map
        (Equiv.funUnique (Fin 0 → Fin (cp pF L secBits'').blockLen → Bool)
          (Fin pF.keyLen → Bool)).symm :=
    (Probability.PMF.uniformOfFintype_map_equiv _).symm
  rw [e, PMF.bind_map]
  change (BitString.uniformList pF.keyLen).bind _ = _
  rw [BitString.uniformList, PMF.bind_map]
  refine congrArg (PMF.bind _) ?_
  funext k
  simp only [Function.comp_apply]
  rw [pfOracle_congr (cp pF L secBits'') (g := fun xs => PMF.pure (cascade F (List.ofFn k) xs))
    (g' := eagerG _ 0 _ 0 (ansK pF F 0) ((Equiv.funUnique _ _).symm k)) (fun xs hxs => by
      unfold eagerG ansK
      simp [PRF.funWord, Equiv.funUnique])]

/-! ### The advantage bound -/

section Adv

variable (secBits kappa n ell secBits' : ℕ) (fpad : List Bool)
  (F : List Bool → List Bool → List Bool)

theorem outputsOne_toReal_eq {σ : Type} (r : PMF (List Bool × σ)) :
    outputsOne r = ((r.map Prod.fst) [true]).toReal := GGM.outputsOne_eq r

/-- **The advantage bound of Theorem 6.7.** -/
theorem adv_le (f : Impl PRF.sig) (hf : Computes (pFn secBits kappa n) f F)
    (hw : PRF.WellFormed (pFn secBits kappa n) f) (hpad : kappa + fpad.length = n)
    (impl : Impl PRF.sig) (himpl : IsNMAC (pFn secBits kappa n) ell secBits' fpad F impl)
    (t t1 t3 : ℕ) (hell : ell + 1 ≤ 2 ^ t1) (A B₁ B₂ B₃ : Machine 1) (hT : A.time ≤ 2 ^ t)
    (h1 : Red1Law secBits kappa n ell secBits' fpad F A B₁)
    (h2 : Red2Law secBits kappa n ell secBits' t A B₂) (hT3 : B₂.time ≤ 2 ^ t3)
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
    rw [outputsOne_toReal_eq, b2_real secBits kappa n ell secBits' F t A B₂ h2]
  have hI2 := b2_ideal_le secBits kappa n ell secBits' t A B₂ h2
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

/-! ### Security in bits -/

theorem pow_le_mul_pow {c X : ℝ} (hc : 1 ≤ c) (hcX : c ≤ X) (k : ℕ) (hk : 1 ≤ k) :
    c ^ k ≤ c * X ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ, Nat.add_sub_cancel, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hcX j) (by linarith)

/-- **The arithmetic of the bound.** -/
theorem nmac_bits {secBits secBits' kappa t1 e R c : ℕ} {d x y T T3 : ℝ} (hc : 1 ≤ c)
    (hcX : (c : ℝ) < 2 ^ secBits') (hT0 : 0 ≤ T) (hT : T ≤ 2 * c) (hT30 : 0 ≤ T3)
    (hT3 : T3 ≤ 2 * (R * (c : ℝ) ^ e))
    (hd : |d| ≤ |x| + T * T * (1 / 2 ^ kappa + 2 ^ t1 * T3 * |y|))
    (hx : (2 : ℝ) ^ secBits * x ^ 2 ≤ R * (c : ℝ) ^ e)
    (hy : (2 : ℝ) ^ secBits * y ^ 2 ≤ (R : ℝ) ^ (e + 1) * (c : ℝ) ^ (e * e))
    (hR : 1 ≤ R)
    (hpar : 2 ^ ((e * e + 2 * e + 4) * secBits' + 2 * t1 + 10) * R ^ (e + 3) ≤ 2 ^ secBits)
    (hk : 2 ^ (2 * secBits' + 4) ≤ 2 ^ kappa) :
    (2 : ℝ) ^ secBits' * d ^ 2 ≤ c := by
  set X : ℝ := 2 ^ secBits'
  set C : ℝ := (c : ℝ)
  have hC1 : (1 : ℝ) ≤ C := by simp only [C]; exact_mod_cast hc
  have hX : 0 < X := by positivity
  have hCX : C ≤ X := hcX.le
  have hL : (0 : ℝ) < 2 ^ secBits := by positivity
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hpar' : (2 : ℝ) ^ 10 * (2 ^ t1) ^ 2 * (R : ℝ) ^ (e + 3) * X ^ (e * e + 2 * e + 4) ≤
      2 ^ secBits := by
    have : ((2 ^ ((e * e + 2 * e + 4) * secBits' + 2 * t1 + 10) * R ^ (e + 3) : ℕ) : ℝ) ≤
        ((2 ^ secBits : ℕ) : ℝ) := by exact_mod_cast hpar
    push_cast at this
    calc (2 : ℝ) ^ 10 * (2 ^ t1) ^ 2 * (R : ℝ) ^ (e + 3) * X ^ (e * e + 2 * e + 4)
        = 2 ^ ((e * e + 2 * e + 4) * secBits' + 2 * t1 + 10) * (R : ℝ) ^ (e + 3) := by
          have h2 : (2 : ℝ) ^ ((e * e + 2 * e + 4) * secBits' + 2 * t1 + 10) =
              X ^ (e * e + 2 * e + 4) * (2 ^ t1) ^ 2 * 2 ^ 10 := by
            simp only [X]
            rw [mul_comm (e * e + 2 * e + 4) secBits', pow_add, pow_add, pow_mul, mul_comm 2 t1,
              pow_mul]
          rw [h2]; ring
      _ ≤ _ := this
  have hk' : (2 : ℝ) ^ 8 * X ^ 4 ≤ (2 ^ kappa) ^ 2 := by
    have : ((2 ^ (2 * secBits' + 4) : ℕ) : ℝ) ≤ ((2 ^ kappa : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at this
    have h2 := pow_le_pow_left₀ (by positivity) this 2
    calc (2 : ℝ) ^ 8 * X ^ 4 = ((2 : ℝ) ^ (2 * secBits' + 4)) ^ 2 := by
          simp only [X]; rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
      _ ≤ _ := h2
  -- the three terms
  set u := |x|
  set v := T * T * (1 / 2 ^ kappa)
  set w := T * T * (2 ^ t1 * T3 * |y|)
  have hu : 9 * X * u ^ 2 ≤ C := by
    have hu2 : u ^ 2 = x ^ 2 := sq_abs x
    have hce : C ^ e ≤ C * X ^ e := by
      calc C ^ e ≤ C ^ (e + 1) := pow_le_pow_right₀ hC1 (by omega)
        _ ≤ C * X ^ (e + 1 - 1) := pow_le_mul_pow hC1 hCX (e + 1) (by omega)
        _ = C * X ^ e := by rw [Nat.add_sub_cancel]
    have h9 : 9 * (R : ℝ) * X ^ (e + 1) ≤ 2 ^ secBits := by
      refine le_trans ?_ hpar'
      have hXe : X ^ (e + 1) ≤ X ^ (e * e + 2 * e + 4) :=
        pow_le_pow_right₀ (by simp only [X]; exact one_le_pow₀ (by norm_num)) (by nlinarith)
      have hRe : (R : ℝ) ≤ R ^ (e + 3) := by
        calc (R : ℝ) = R ^ 1 := (pow_one _).symm
          _ ≤ R ^ (e + 3) := pow_le_pow_right₀ hRr (by omega)
      have h1t : (1 : ℝ) ≤ (2 ^ t1) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      have hXp : 0 ≤ X ^ (e + 1) := by positivity
      calc 9 * (R : ℝ) * X ^ (e + 1) ≤ 2 ^ 10 * 1 * R ^ (e + 3) * X ^ (e * e + 2 * e + 4) := by
            gcongr
            · norm_num
        _ ≤ _ := by gcongr
    have : 2 ^ secBits * (9 * X * u ^ 2) ≤ 2 ^ secBits * C := by
      calc 2 ^ secBits * (9 * X * u ^ 2) = 9 * X * (2 ^ secBits * x ^ 2) := by rw [hu2]; ring
        _ ≤ 9 * X * (R * C ^ e) := by gcongr
        _ ≤ 9 * X * (R * (C * X ^ e)) := by gcongr
        _ = C * (9 * R * X ^ (e + 1)) := by ring
        _ ≤ C * 2 ^ secBits := by gcongr
        _ = 2 ^ secBits * C := by ring
    exact le_of_mul_le_mul_left this hL
  have hv : 9 * X * v ^ 2 ≤ C := by
    have hK : (0 : ℝ) < 2 ^ kappa := by positivity
    have hT4 : (T * T) ^ 2 ≤ 16 * C ^ 4 := by
      have := mul_le_mul hT hT hT0 (by linarith)
      nlinarith
    have hc4 : C ^ 4 ≤ C * X ^ 3 := pow_le_mul_pow hC1 hCX 4 (by norm_num)
    have : (2 ^ kappa) ^ 2 * (9 * X * v ^ 2) ≤ (2 ^ kappa) ^ 2 * C := by
      calc (2 ^ kappa) ^ 2 * (9 * X * v ^ 2) = 9 * X * (T * T) ^ 2 := by
            simp only [v]; field_simp
        _ ≤ 9 * X * (16 * (C * X ^ 3)) := by gcongr; linarith
        _ = C * (144 * X ^ 4) := by ring
        _ ≤ C * (2 ^ 8 * X ^ 4) := by gcongr; norm_num
        _ ≤ C * (2 ^ kappa) ^ 2 := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left this (by positivity)
  have hw : 9 * X * w ^ 2 ≤ C := by
    have hT4 : (T * T) ^ 2 ≤ 16 * C ^ 4 := by
      have := mul_le_mul hT hT hT0 (by linarith)
      nlinarith
    have hT32 : T3 ^ 2 ≤ 4 * (R ^ 2 * C ^ (2 * e)) := by
      have h := pow_le_pow_left₀ hT30 hT3 2
      calc T3 ^ 2 ≤ (2 * (R * C ^ e)) ^ 2 := h
        _ = 4 * (R ^ 2 * C ^ (2 * e)) := by ring
    have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
    have hk : C ^ (4 + 2 * e + e * e) ≤ C * X ^ (e * e + 2 * e + 4 - 1) :=
      le_trans (le_of_eq (by ring_nf)) (pow_le_mul_pow hC1 hCX (e * e + 2 * e + 4) (by omega))
    have hXk : X * X ^ (e * e + 2 * e + 4 - 1) = X ^ (e * e + 2 * e + 4) := by
      rw [← pow_succ']; congr 1
    have : 2 ^ secBits * (9 * X * w ^ 2) ≤ 2 ^ secBits * C := by
      calc 2 ^ secBits * (9 * X * w ^ 2)
          = 9 * X * (T * T) ^ 2 * (2 ^ t1) ^ 2 * T3 ^ 2 * (2 ^ secBits * y ^ 2) := by
            simp only [w]; rw [← hy2]; ring
        _ ≤ 9 * X * (16 * C ^ 4) * (2 ^ t1) ^ 2 * (4 * (R ^ 2 * C ^ (2 * e))) *
            ((R : ℝ) ^ (e + 1) * C ^ (e * e)) := by gcongr
        _ = 576 * (2 ^ t1) ^ 2 * (R : ℝ) ^ (e + 3) * X * C ^ (4 + 2 * e + e * e) := by ring
        _ ≤ 576 * (2 ^ t1) ^ 2 * (R : ℝ) ^ (e + 3) * X * (C * X ^ (e * e + 2 * e + 4 - 1)) := by
            gcongr
        _ = C * (576 * (2 ^ t1) ^ 2 * (R : ℝ) ^ (e + 3) * X ^ (e * e + 2 * e + 4)) := by
            rw [← hXk]; ring
        _ ≤ C * (2 ^ 10 * (2 ^ t1) ^ 2 * (R : ℝ) ^ (e + 3) * X ^ (e * e + 2 * e + 4)) := by
            gcongr; norm_num
        _ ≤ C * 2 ^ secBits := by gcongr
        _ = 2 ^ secBits * C := by ring
    exact le_of_mul_le_mul_left this hL
  have hd' : |d| ≤ u + v + w := by simp only [u, v, w]; linarith [hd]
  have hu0 : 0 ≤ u := abs_nonneg _
  have hv0 : 0 ≤ v := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hsq : d ^ 2 ≤ (u + v + w) ^ 2 := by
    rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg _) hd' 2
  have h3 : (u + v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
    nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (u - w)]
  nlinarith

/-- **Theorem 6.7 given the reductions**: NMAC is a secure PRF on `X^{≤ℓ}` with `λ'` bits. -/
theorem secure_of_reductionLaws (secBits kappa n ell secBits' t1 e R : ℕ) (fpad : List Bool)
    (F : List Bool → List Bool → List Bool) (f : Impl PRF.sig)
    (hf : Computes (pFn secBits kappa n) f F) (hw : PRF.WellFormed (pFn secBits kappa n) f)
    (hpad : kappa + fpad.length = n) (hsec : PRF.Secure (pFn secBits kappa n) f)
    (impl : Impl PRF.sig) (himpl : IsNMAC (pFn secBits kappa n) ell secBits' fpad F impl)
    (hell : ell + 1 ≤ 2 ^ t1)
    (hred : ∀ A : Machine 1, ∃ B₁ B₂ : Machine 1,
      Red1Law secBits kappa n ell secBits' fpad F A B₁ ∧
      Red2Law secBits kappa n ell secBits' (Nat.log 2 A.time + 1) A B₂ ∧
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
  have hadv := adv_le secBits kappa n ell secBits' fpad F f hf hw hpad impl himpl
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

end Foundations.NMAC
