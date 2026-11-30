import Definitions.Def_Foundations_Cascade_Hybrid

/-!
# The cascade is a prefix-free secure PRF (Boneh–Shoup Theorem 6.4), at the level of laws

Boneh–Shoup (v0.6), Section 6.4.2, Theorem 6.4 (p. 229), for a PRF `F` over `(K, X, K)`
(`pF = prfP λ κ n`, `F` computing the function `F'`) and an implementation of the cascade `F*`
with the laws `IsCascade` (parameters `cascadeParams pF ℓ λ'`).

## The hybrid argument (`adv_eq`)

With the hybrids and the mixed games of `Def_Foundations_Cascade_Hybrid`, for `ℓ ≤ 2^{t₁}` and
`A.time ≤ 2^{t₂}` and every PRF adversary `B` with the reduction law `ReductionLaw … t₁ t₂ A B`:

  `PRFpfadv[A, F*] = 2^{t₁} · 2^{t₂} · PRFadv[B, F]`   (signed),

the book's `Q ℓ · PRFadv[B, F]` with `ℓ` replaced by `2^{t₁}` and the query bound `Q` by `2^{t₂}`
(a machine makes at most `A.time` queries). Telescoping is over the position `i` (`mix ω i` to
`mix ω (i + 1)`) and then over the level `ω` (`hyb ω` to `hyb (ω + 1)`).

## Security in bits (`pfSecure_of_reductionLaw`)

If `F` has `λ` bits, `ℓ ≤ 2^{t₁}`, and every `A` has a `B` with the reduction law at
`t₂ = ⌊log₂ A.time⌋ + 1` and `cost B ≤ c₀ · (cost A)^e`, then `F*` is prefix-free secure with `λ'`
bits as soon as `2^{(e + 2) λ' + 2 t₁ + 2} · c₀ ≤ 2^λ` (the arithmetic `GGM.bits_core`).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.Cascade

open SigabaNeo Cslib NMAC
open scoped ENNReal

section Adv

variable (secBits kappa n ell secBits' t1 t2 : ℕ) (F : List Bool → List Bool → List Bool)

/-- The PRF parameters. -/
abbrev pP : PRF.Params := prfP secBits kappa n

/-- `A`'s probability of output `1` in hybrid `j`. -/
noncomputable def hq (A : Machine 1) (j : ℕ) : ℝ≥0∞ := hyb (pP secBits kappa n) ell secBits' F A j [true]

/-- `A`'s probability of output `1` in `mix ω i`. -/
noncomputable def mq (A : Machine 1) (ω i : ℕ) : ℝ≥0∞ :=
  mix (pP secBits kappa n) ell secBits' F A ω i [true]

/-- `B`'s probability of output `1` at `(ω, i)` in Experiment 0. -/
noncomputable def realQ (A : Machine 1) (ω i : ℕ) : ℝ≥0∞ :=
  if ω < ell then mq secBits kappa n ell secBits' F A ω i
  else idealOut (pP secBits kappa n) ell secBits' A [true]

/-- `B`'s probability of output `1` at `(ω, i)` in Experiment 1. -/
noncomputable def idealQ (A : Machine 1) (ω i : ℕ) : ℝ≥0∞ :=
  if ω < ell then mq secBits kappa n ell secBits' F A ω (i + 1)
  else idealOut (pP secBits kappa n) ell secBits' A [true]

variable (f : Impl PRF.sig)

/-- **`B` in Experiment 0.** -/
theorem accept_real (hf : Computes (pP secBits kappa n) f F)
    (hFl : ∀ t a : List Bool, t.length = kappa → a.length = n → (F t a).length = kappa) (A B : Machine 1)
    (hB : ReductionLaw (pP secBits kappa n) ell secBits' F t1 t2 A B) :
    ((PRF.prfExp (pP secBits kappa n) (PRF.realFun (pP secBits kappa n) f) B).map Prod.fst)
        [true] =
      ∑ ω ∈ Finset.range (2 ^ t1), ((2 ^ t1 : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ i ∈ Finset.range (2 ^ t2), ((2 ^ t2 : ℕ) : ℝ≥0∞)⁻¹ *
          realQ secBits kappa n ell secBits' F A ω i := by
  set pF := pP secBits kappa n
  have e1 : (PRF.prfExp pF (PRF.realFun pF f) B).map Prod.fst =
      (uniformWord kappa).bind fun k => redLaw pF ell secBits' F t1 t2 A (F k) := by
    rw [GGM.prfExp_map, PRF.realFun, PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro k hk
    have hl := BitString.length_of_mem_support_uniformList hk
    simp only [Function.comp_apply]
    rw [← hB (F k) (fun x hx => hFl k x hl hx), GGM.evalOracle_congr pF.inLen (fun x hx => hf k x hl hx)]
  rw [e1]
  unfold redLaw
  rw [PMF.bind_comm]
  simp_rw [PMF.bind_comm (uniformWord kappa)]
  rw [GGM.bind2_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold realQ mq
  by_cases hω : ω < ell
  · simp only [if_pos hω]
    exact congrArg (fun μ : PMF (List Bool) => μ [true]) (real_step pF ell secBits' F A ω i hω)
  · simp only [if_neg hω]
    unfold redOut
    simp only [if_neg hω]
    rw [PMF.bind_const]

/-- **`B` in Experiment 1.** -/
theorem accept_ideal (A B : Machine 1)
    (hB : ReductionLaw (pP secBits kappa n) ell secBits' F t1 t2 A B) :
    ((PRF.prfExp (pP secBits kappa n) (PRF.idealFun (pP secBits kappa n)) B).map Prod.fst)
        [true] =
      ∑ ω ∈ Finset.range (2 ^ t1), ((2 ^ t1 : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ i ∈ Finset.range (2 ^ t2), ((2 ^ t2 : ℕ) : ℝ≥0∞)⁻¹ *
          idealQ secBits kappa n ell secBits' F A ω i := by
  set pF := pP secBits kappa n
  have e1 : (PRF.prfExp pF (PRF.idealFun pF) B).map Prod.fst =
      (Probability.PMF.uniformOfFintype (PRF.Funs n kappa)).bind fun R =>
        redLaw pF ell secBits' F t1 t2 A (funOf pF R) := by
    rw [GGM.prfExp_map, PRF.idealFun, PMF.bind_map]
    refine congrArg (PMF.bind _) ?_
    funext R
    exact hB (funOf pF R) (fun x _ => PRF.funWord_length _)
  rw [e1]
  unfold redLaw
  rw [PMF.bind_comm]
  simp_rw [PMF.bind_comm (Probability.PMF.uniformOfFintype (PRF.Funs n kappa))]
  rw [GGM.bind2_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold idealQ mq
  by_cases hω : ω < ell
  · simp only [if_pos hω]
    exact congrArg (fun μ : PMF (List Bool) => μ [true]) (ideal_step pF ell secBits' F A ω i hω)
  · simp only [if_neg hω]
    unfold redOut
    simp only [if_neg hω]
    rw [PMF.bind_const]

/-- **The hybrid argument**, for any law of Experiment 0 that is hybrid `0`:
`PRFpfadv[A, F*] = 2^{t₁} · 2^{t₂} · PRFadv[B, F]`, signed, for `ℓ ≤ 2^{t₁}` and `A.time ≤ 2^{t₂}`. -/
theorem adv_eq_gen (hell : ell ≤ 2 ^ t1) (hf : Computes (pP secBits kappa n) f F)
    (hFl : ∀ t a : List Bool, t.length = kappa → a.length = n → (F t a).length = kappa)
    (gLaw : PMF (List (List Bool) → PMF (List Bool))) (A B : Machine 1)
    (h0 : (PrefixFreePRF.pfExp (cascadeParams (pP secBits kappa n) ell secBits') gLaw A).map
      Prod.fst = hyb (pP secBits kappa n) ell secBits' F A 0)
    (hT : A.time ≤ 2 ^ t2)
    (hB : ReductionLaw (pP secBits kappa n) ell secBits' F t1 t2 A B) :
    outputsOne (PrefixFreePRF.pfExp (cascadeParams (pP secBits kappa n) ell secBits') gLaw A) -
      outputsOne (PrefixFreePRF.pfExp (cascadeParams (pP secBits kappa n) ell secBits')
        (PrefixFreePRF.idealFun (cascadeParams (pP secBits kappa n) ell secBits')) A) =
      2 ^ t1 * 2 ^ t2 *
        (outputsOne (PRF.prfExp (pP secBits kappa n) (PRF.realFun (pP secBits kappa n) f) B) -
          outputsOne (PRF.prfExp (pP secBits kappa n) (PRF.idealFun (pP secBits kappa n)) B)) := by
  set pF := pP secBits kappa n
  have hA0 : outputsOne (PrefixFreePRF.pfExp (cascadeParams pF ell secBits') gLaw A) =
        (hq secBits kappa n ell secBits' F A 0).toReal := by
    rw [GGM.outputsOne_eq, h0]; rfl
  have hAl : outputsOne (PrefixFreePRF.pfExp (cascadeParams pF ell secBits')
      (PrefixFreePRF.idealFun (cascadeParams pF ell secBits')) A) =
        (hq secBits kappa n ell secBits' F A ell).toReal := by
    rw [GGM.outputsOne_eq]
    exact congrArg (fun μ : PMF (List Bool) => (μ [true]).toReal) (ideal_eq_hyb pF ell secBits' F A)
  have hB0 : outputsOne (PRF.prfExp pF (PRF.realFun pF f) B) =
      ∑ ω ∈ Finset.range (2 ^ t1), (∑ i ∈ Finset.range (2 ^ t2),
        (realQ secBits kappa n ell secBits' F A ω i).toReal / (2 ^ t2 : ℕ)) / (2 ^ t1 : ℕ) := by
    rw [GGM.outputsOne_eq, accept_real secBits kappa n ell secBits' t1 t2 F f hf hFl A B hB,
      GGM.avg2_toReal t1 t2 _ (fun ω i => by
        unfold realQ mq; split_ifs <;> exact PMF.apply_ne_top _ _)]
  have hB1 : outputsOne (PRF.prfExp pF (PRF.idealFun pF) B) =
      ∑ ω ∈ Finset.range (2 ^ t1), (∑ i ∈ Finset.range (2 ^ t2),
        (idealQ secBits kappa n ell secBits' F A ω i).toReal / (2 ^ t2 : ℕ)) / (2 ^ t1 : ℕ) := by
    rw [GGM.outputsOne_eq, accept_ideal secBits kappa n ell secBits' t1 t2 F A B hB,
      GGM.avg2_toReal t1 t2 _ (fun ω i => by
        unfold idealQ mq; split_ifs <;> exact PMF.apply_ne_top _ _)]
  have hin : ∀ ω ∈ Finset.range (2 ^ t1),
      (∑ i ∈ Finset.range (2 ^ t2), (realQ secBits kappa n ell secBits' F A ω i).toReal /
          (2 ^ t2 : ℕ)) / (2 ^ t1 : ℕ) -
        (∑ i ∈ Finset.range (2 ^ t2), (idealQ secBits kappa n ell secBits' F A ω i).toReal /
          (2 ^ t2 : ℕ)) / (2 ^ t1 : ℕ) =
      (if ω < ell then (hq secBits kappa n ell secBits' F A ω).toReal -
          (hq secBits kappa n ell secBits' F A (ω + 1)).toReal
        else 0) / (2 ^ t2 : ℕ) / (2 ^ t1 : ℕ) := by
    intro ω _
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp only [← sub_div]
    rw [← Finset.sum_div]
    congr 2
    unfold realQ idealQ
    by_cases hω : ω < ell
    · simp only [if_pos hω]
      rw [Finset.sum_range_sub' (fun i => (mq secBits kappa n ell secBits' F A ω i).toReal)]
      unfold mq hq
      rw [mix_zero pF ell secBits' F A ω, mix_top pF ell secBits' F A ω _ hT]
    · simp only [if_neg hω, sub_self, Finset.sum_const_zero]
  rw [hA0, hAl, hB0, hB1, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hin]
  simp only [div_div]
  rw [← Finset.sum_div]
  have hsplit : ∑ ω ∈ Finset.range (2 ^ t1),
      (if ω < ell then (hq secBits kappa n ell secBits' F A ω).toReal -
          (hq secBits kappa n ell secBits' F A (ω + 1)).toReal
        else 0) =
      ∑ ω ∈ Finset.range ell,
        ((hq secBits kappa n ell secBits' F A ω).toReal -
          (hq secBits kappa n ell secBits' F A (ω + 1)).toReal) := by
    rw [← Finset.sum_range_add_sum_Ico _ hell]
    rw [Finset.sum_congr rfl (fun ω hω => if_pos (Finset.mem_range.mp hω)),
      Finset.sum_congr rfl (fun ω hω => if_neg (by
        have := (Finset.mem_Ico.mp hω).1; omega)), Finset.sum_const_zero, add_zero]
  rw [hsplit, Finset.sum_range_sub' (fun ω => (hq secBits kappa n ell secBits' F A ω).toReal)]
  have h1 : ((2 ^ t2 : ℕ) : ℝ) = 2 ^ t2 := by push_cast; ring
  have h2 : ((2 ^ t1 : ℕ) : ℝ) = 2 ^ t1 := by push_cast; ring
  rw [h1, h2]
  field_simp

/-- **The hybrid argument (Theorem 6.4)**: `PRFpfadv[A, F*] = 2^{t₁} · 2^{t₂} · PRFadv[B, F]`,
signed, for `ℓ ≤ 2^{t₁}` and `A.time ≤ 2^{t₂}`. -/
theorem adv_eq (hell : ell ≤ 2 ^ t1) (hf : Computes (pP secBits kappa n) f F)
    (hFl : ∀ t a : List Bool, t.length = kappa → a.length = n → (F t a).length = kappa)
    (impl : Impl PRF.sig) (himpl : IsCascade (pP secBits kappa n) ell secBits' F impl)
    (A B : Machine 1) (hT : A.time ≤ 2 ^ t2)
    (hB : ReductionLaw (pP secBits kappa n) ell secBits' F t1 t2 A B) :
    outputsOne (PrefixFreePRF.pfExp (cascadeParams (pP secBits kappa n) ell secBits')
        (PrefixFreePRF.realFun (cascadeParams (pP secBits kappa n) ell secBits') impl) A) -
      outputsOne (PrefixFreePRF.pfExp (cascadeParams (pP secBits kappa n) ell secBits')
        (PrefixFreePRF.idealFun (cascadeParams (pP secBits kappa n) ell secBits')) A) =
      2 ^ t1 * 2 ^ t2 *
        (outputsOne (PRF.prfExp (pP secBits kappa n) (PRF.realFun (pP secBits kappa n) f) B) -
          outputsOne (PRF.prfExp (pP secBits kappa n) (PRF.idealFun (pP secBits kappa n)) B)) :=
  adv_eq_gen secBits kappa n ell secBits' t1 t2 F f hell hf hFl _ A B
    (real_eq_hyb0 (pP secBits kappa n) ell secBits' F A impl himpl) hT hB

end Adv

/-- **Theorem 6.4 given a reduction**: if `F` (computing `F'`) has `λ` bits, `F*` has the laws of
the cascade, every adversary `A` has a PRF adversary `B` with the reduction law at
`t₂ = ⌊log₂ A.time⌋ + 1` and `cost B ≤ c₀ · (cost A)^e`, and
`2^{(e + 2) λ' + 2 t₁ + 2} · c₀ ≤ 2^λ` with `ℓ ≤ 2^{t₁}`, then `F*` is prefix-free secure with
`λ'` bits. -/
theorem pfSecure_of_reductionLaw (secBits kappa n ell secBits' t1 e c0 : ℕ)
    (hell : ell ≤ 2 ^ t1) (f : Impl PRF.sig) (F : List Bool → List Bool → List Bool)
    (hf : Computes (prfP secBits kappa n) f F)
    (hFl : ∀ t a : List Bool, t.length = kappa → a.length = n → (F t a).length = kappa)
    (hsec : PRF.Secure (prfP secBits kappa n) f)
    (impl : Impl PRF.sig) (himpl : IsCascade (prfP secBits kappa n) ell secBits' F impl)
    (hred : ∀ A : Machine 1, ∃ B : Machine 1,
      ReductionLaw (prfP secBits kappa n) ell secBits' F t1 (Nat.log 2 A.time + 1) A B ∧
        B.cost ≤ c0 * A.cost ^ e)
    (hpar : 2 ^ ((e + 2) * secBits' + 2 * t1 + 2) * c0 ≤ 2 ^ secBits) :
    PrefixFreePRF.PrefixFreeSecure (cascadeParams (prfP secBits kappa n) ell secBits') impl := by
  intro A
  obtain ⟨B, hB, hc⟩ := hred A
  have hc1 := A.one_le_cost
  have htc : A.time ≤ A.cost := Nat.le_add_right _ _
  obtain ⟨hT, ht2⟩ := GGM.log_bounds A.time A.cost hc1 htc
  have hadv := adv_eq secBits kappa n ell secBits' t1 (Nat.log 2 A.time + 1) F f hell hf hFl impl
    himpl A B hT hB
  unfold IndistBits
  obtain ⟨h0, h1⟩ := GGM.outputsOne_mem01 (PrefixFreePRF.pfExp
    (cascadeParams (prfP secBits kappa n) ell secBits')
    (PrefixFreePRF.realFun (cascadeParams (prfP secBits kappa n) ell secBits') impl) A)
  obtain ⟨h2, h3⟩ := GGM.outputsOne_mem01 (PrefixFreePRF.pfExp
    (cascadeParams (prfP secBits kappa n) ell secBits')
    (PrefixFreePRF.idealFun (cascadeParams (prfP secBits kappa n) ell secBits')) A)
  refine GGM.bits_core (k := secBits) (e := e) (F := c0) hc1 ht2 hadv
    (GGM.sq_sub_le_one h0 h1 h2 h3) ?_ hpar
  have := hsec B
  unfold IndistBits at this
  calc (2 : ℝ) ^ secBits * _ ≤ (B.cost : ℝ) := this
    _ ≤ ((c0 * A.cost ^ e : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (c0 : ℝ) * (A.cost : ℝ) ^ e := by push_cast; ring

end Foundations.Cascade
