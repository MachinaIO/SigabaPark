import Definitions.Def_Foundations_NMAC_Collide
import Definitions.Def_Foundations_Impl_HMAC_Secure

/-!
# NMAC (Theorem 6.7): the PRF hop on the outer key and the collision bound

Boneh–Shoup (v0.6), Theorem 6.7 (p. 233) via Theorem 6.5 and PRF(UHF) composition
(Section 7.3.1). For `F` over `(K, X, K)` computing `F'` (`pF = prfP λ κ n`), the pad `fpad` of
`n − κ` bits, and NMAC with the laws `IsNMAC` on `pN = nmacParams pF ℓ λ'`:

* **Game 0** (Experiment 0): `(k₁, k₂) ←R K²`, answers `F'(k₂, H_{k₁}(xs))` with
  `H_{k₁}(xs) = F*(k₁, xs) ‖ fpad`.
* **Game 1**: `k₁ ←R K`, `f ←R Funs[X, K]`, answers `f(H_{k₁}(xs))`.
* **Game 2** (Experiment 1): fresh answers.

`Red1Law`: the PRF adversary `B₁` of `F` draws `k₁ ←R K` and answers `A`'s queries `xs` with its
oracle at `H_{k₁}(xs)`. `b1_real`: `B₁` in Experiment 0 of Attack Game 4.2 is Game 0;
`b1_ideal_eq`: `B₁` in Experiment 1 is Game 1, which is the average over `k₁` of the lazy
challenger `colO` of `f ∘ K_{k₁}` (`colO_eq_eager`, `K_{k₁} = wordFun n ∘ H_{k₁}`).

`game1_close`: `|Pr[Game 1 → 1] − Pr[Game 2 → 1]| ≤ E_{k₁}[Pr_{Game 2}[collision of K_{k₁}]]`
(`colO_abs_sub_le`, averaged over `k₁`; the run of Game 2 does not read `k₁`).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.NMAC

open SigabaNeo Cslib Foundations.Cascade
open scoped ENNReal

section Hop

variable (secBits kappa n ell secBits' : ℕ) (fpad : List Bool)
  (F : List Bool → List Bool → List Bool)

/-- The parameters of the PRF `F`. -/
abbrev pFn : PRF.Params := prfP secBits kappa n

/-- The parameters of NMAC. -/
abbrev pN : PrefixFreePRF.Params := nmacParams (pFn secBits kappa n) ell secBits'

/-- The keyed hash `H_{k₁}(xs) = F*(k₁, xs) ‖ fpad`. -/
def hashH (k1 : List Bool) (xs : List (List Bool)) : List Bool := cascade F k1 xs ++ fpad

/-- The hash as a typed point of `X`. -/
def hashK (k1 : List Bool) (xs : List (List Bool)) : Fin n → Bool :=
  PRF.wordFun n (hashH fpad F k1 xs)

/-- The output law of `A` against the challenger on `X^{≤ℓ}` answering `g`. -/
noncomputable def vlOut (g : List (List Bool) → PMF (List Bool)) (A : Machine 1) :
    PMF (List Bool) :=
  (A.runWith (VarPRF.vlOracle (pN secBits kappa n ell secBits') g)
    (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits')) []).map Prod.fst

/-- **The law of `B₁`**: against every deterministic oracle `V`, `k₁ ←R K` and `A` against the
answers `V(H_{k₁}(xs))`. -/
def Red1Law (A B : Machine 1) : Prop :=
  ∀ V : List Bool → List Bool,
    (B.runWith (PRF.evalOracle n fun x => PMF.pure (V x)) (PRF.paramsWord (pFn secBits kappa n)) ()).map
      Prod.fst =
      (uniformWord kappa).bind fun k1 =>
        vlOut secBits kappa n ell secBits' (fun xs => PMF.pure (V (hashH fpad F k1 xs))) A

/-- Game 2 (fresh answers). -/
noncomputable def game2 (A : Machine 1) : PMF (List Bool) :=
  vlOut secBits kappa n ell secBits' (fun _ => uniformWord kappa) A

theorem nmacFun_split (k1 k2 : List Bool) (hk1 : k1.length = kappa) (xs : List (List Bool)) :
    nmacFun F kappa fpad (k1 ++ k2) xs = F k2 (hashH fpad F k1 xs) := by
  unfold nmacFun hashH
  rw [List.take_left' hk1, List.drop_left' hk1]

/-- **`B₁` in Experiment 0 is Game 0** (Experiment 0 for NMAC). -/
theorem b1_real (f : Impl PRF.sig) (hf : Computes (pFn secBits kappa n) f F)
    (impl : Impl PRF.sig) (himpl : IsNMAC (pFn secBits kappa n) ell secBits' fpad F impl)
    (A B : Machine 1) (hB : Red1Law secBits kappa n ell secBits' fpad F A B) :
    (PRF.prfExp (pFn secBits kappa n) (PRF.realFun (pFn secBits kappa n) f) B).map Prod.fst =
      (VarPRF.vlExp (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits'))
        (pN secBits kappa n ell secBits') (PrefixFreePRF.realFun (pN secBits kappa n ell secBits') impl)
        A).map Prod.fst := by
  rw [HMAC.prfExp_real _ f F hf B]
  have e : ∀ k, (B.runWith (PRF.evalOracle (pFn secBits kappa n).inLen fun x => PMF.pure (F k x))
      (PRF.paramsWord (pFn secBits kappa n)) ()).map Prod.fst =
      (uniformWord kappa).bind fun k1 =>
        vlOut secBits kappa n ell secBits' (fun xs => PMF.pure (F k (hashH fpad F k1 xs))) A :=
    fun k => hB (F k)
  simp only [e]
  unfold VarPRF.vlExp PrefixFreePRF.realFun
  rw [PMF.map_bind, PMF.bind_map]
  change _ = (BitString.uniformList (kappa + kappa)).bind _
  rw [BitString.uniformList_add, PMF.bind_comm, PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k1 hk1
  have hk1' : k1.length = kappa := BitString.length_of_mem_support_uniformList hk1
  rw [PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro k2 hk2
  have hk2' : k2.length = kappa := BitString.length_of_mem_support_uniformList hk2
  simp only [Function.comp_apply, vlOut]
  rw [VarPRF.vlOracle_congr _ (g := fun xs => PrefixFreePRF.eval _ impl (k1 ++ k2) xs)
    (g' := fun xs => PMF.pure (F k2 (hashH fpad F k1 xs))) (fun xs hxs => by
      rw [himpl _ xs (by simp only [List.length_append, hk1', hk2']; rfl) hxs]
      exact congrArg PMF.pure (nmacFun_split kappa fpad F k1 k2 hk1' xs))]

/-- **`B₁` in Experiment 1 is Game 1**, the average over `k₁` of the lazy challenger of
`f ∘ K_{k₁}`. -/
theorem b1_ideal_eq (A B : Machine 1) (hB : Red1Law secBits kappa n ell secBits' fpad F A B) :
    (PRF.prfExp (pFn secBits kappa n) (PRF.idealFun (pFn secBits kappa n)) B).map Prod.fst =
      (uniformWord kappa).bind fun k1 =>
        (A.runWith (colO (pN secBits kappa n ell secBits') (hashK n fpad F k1))
          (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits')) []).map Prod.fst := by
  rw [HMAC.prfExp_ideal]
  have e : ∀ R : PRF.Funs (pFn secBits kappa n).inLen (pFn secBits kappa n).outLen,
      (B.runWith (PRF.evalOracle (pFn secBits kappa n).inLen fun x =>
        PMF.pure (PRF.funWord (R (PRF.wordFun (pFn secBits kappa n).inLen x))))
        (PRF.paramsWord (pFn secBits kappa n)) ()).map Prod.fst =
      (uniformWord kappa).bind fun k1 =>
        vlOut secBits kappa n ell secBits'
          (fun xs => PMF.pure (PRF.funWord (R (PRF.wordFun n (hashH fpad F k1 xs))))) A :=
    fun R => hB _
  simp only [e]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) ?_
  funext k1
  rw [colO_eq_eager]
  rfl

/-- **Game 1 is close to Game 2**: up to the average probability of a collision of `K_{k₁}`
among the inputs of Game 2. -/
theorem game1_close (A : Machine 1) :
    |((((uniformWord kappa).bind fun k1 =>
        (A.runWith (colO (pN secBits kappa n ell secBits') (hashK n fpad F k1))
          (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits')) []).map Prod.fst) [true]).toReal) -
      ((game2 secBits kappa n ell secBits' A) [true]).toReal| ≤
      (∑' k1, uniformWord kappa k1 *
        (A.runWith (VarPRF.vlOracle (pN secBits kappa n ell secBits') (fun _ => uniformWord kappa))
          (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits')) []).toOuterMeasure
            {x | Coll (hashK n fpad F k1) x.2}).toReal := by
  set U := uniformWord kappa
  set P2 := (game2 secBits kappa n ell secBits' A) [true]
  set P1 : List Bool → ℝ≥0∞ := fun k1 =>
    ((A.runWith (colO (pN secBits kappa n ell secBits') (hashK n fpad F k1))
      (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits')) []).map Prod.fst) [true]
  set B : List Bool → ℝ≥0∞ := fun k1 =>
    (A.runWith (VarPRF.vlOracle (pN secBits kappa n ell secBits') (fun _ => uniformWord kappa))
      (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits')) []).toOuterMeasure
        {x | Coll (hashK n fpad F k1) x.2}
  have hP2 : P2 ≠ ⊤ := PMF.apply_ne_top _ _
  have hB1 : ∀ k1, B k1 ≤ 1 := fun k1 =>
    by simp only [B]; rw [PMF.toOuterMeasure_apply]
       exact (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans_eq (PMF.tsum_coe _)
  have hP1 : ∀ k1, P1 k1 ≠ ⊤ := fun k1 => PMF.apply_ne_top _ _
  have hBt : ∀ k1, B k1 ≠ ⊤ := fun k1 => ne_top_of_le_ne_top ENNReal.one_ne_top (hB1 k1)
  have hcl : ∀ k1, |(P1 k1).toReal - P2.toReal| ≤ (B k1).toReal := fun k1 =>
    colO_abs_sub_le (pN secBits kappa n ell secBits') (hashK n fpad F k1) A
      (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits'))
  have up : ∀ k1, P1 k1 ≤ P2 + B k1 := by
    intro k1
    have h := (abs_le.mp (hcl k1)).2
    rw [← ENNReal.toReal_le_toReal (hP1 k1) (ENNReal.add_ne_top.mpr ⟨hP2, hBt k1⟩),
      ENNReal.toReal_add hP2 (hBt k1)]
    linarith
  have dn : ∀ k1, P2 ≤ P1 k1 + B k1 := by
    intro k1
    have h := (abs_le.mp (hcl k1)).1
    rw [← ENNReal.toReal_le_toReal hP2 (ENNReal.add_ne_top.mpr ⟨hP1 k1, hBt k1⟩),
      ENNReal.toReal_add (hP1 k1) (hBt k1)]
    linarith
  have hG1 : (U.bind fun k1 => (A.runWith (colO (pN secBits kappa n ell secBits')
      (hashK n fpad F k1)) (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits')) []).map
        Prod.fst) [true] = ∑' k1, U k1 * P1 k1 := PMF.bind_apply _ _ _
  rw [hG1]
  have hS1 : ∑' k1, U k1 = 1 := PMF.tsum_coe U
  have hle1 : ∑' k1, U k1 * P1 k1 ≤ P2 + ∑' k1, U k1 * B k1 := by
    calc ∑' k1, U k1 * P1 k1 ≤ ∑' k1, (U k1 * P2 + U k1 * B k1) :=
          ENNReal.tsum_le_tsum fun k1 => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (up k1) zero_le'
      _ = P2 + ∑' k1, U k1 * B k1 := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, hS1, one_mul]
  have hle2 : P2 ≤ ∑' k1, U k1 * P1 k1 + ∑' k1, U k1 * B k1 := by
    calc P2 = ∑' k1, U k1 * P2 := by rw [ENNReal.tsum_mul_right, hS1, one_mul]
      _ ≤ ∑' k1, (U k1 * P1 k1 + U k1 * B k1) :=
          ENNReal.tsum_le_tsum fun k1 => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dn k1) zero_le'
      _ = _ := ENNReal.tsum_add
  have hSB : ∑' k1, U k1 * B k1 ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∑' k1, U k1 * B k1 ≤ ∑' k1, U k1 := ENNReal.tsum_le_tsum fun k1 =>
          (mul_le_mul_of_nonneg_left (hB1 k1) zero_le').trans_eq (mul_one _)
      _ = 1 := hS1
  have hS1t : ∑' k1, U k1 * P1 k1 ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hP2, hSB⟩) hle1
  have r1 := (ENNReal.toReal_le_toReal hS1t (ENNReal.add_ne_top.mpr ⟨hP2, hSB⟩)).mpr hle1
  have r2 := (ENNReal.toReal_le_toReal hP2 (ENNReal.add_ne_top.mpr ⟨hS1t, hSB⟩)).mpr hle2
  rw [ENNReal.toReal_add hP2 hSB] at r1
  rw [ENNReal.toReal_add hS1t hSB] at r2
  rw [abs_le]
  constructor <;> linarith

end Hop

end Foundations.NMAC
