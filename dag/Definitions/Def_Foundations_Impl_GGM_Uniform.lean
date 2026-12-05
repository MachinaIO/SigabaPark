import Definitions.Def_Foundations_Impl_GGM_Handler
import Definitions.Def_Foundations_Impl_GGM_Pre
import Definitions.Def_Foundations_Impl_GGM_Extract
import Definitions.Def_Foundations_Impl_GGM_Secure
import Definitions.Def_Foundations_HashSign_Uniform

/-!
# The GGM PRF (Theorem 4.10) with constants uniform in the parameters

Boneh–Shoup (v0.6), Section 4.6, Theorem 4.10 (p. 148). The node `Foundations.GGM.secure` states
`∀ p ell λ' t₁, ∃ C F e, …`: the loss factor `F` and the exponent `e` (which multiplies `λ'` in
`2^((e+2) λ' + 2 t₁ + 2) · F · cost(g)^e ≤ 2^λ`) are chosen after the security levels, so they
could make the security clause vacuous. This file redoes the chain

  handler machines → handler routines → kits → reduction → security

with every constant explicit (`hsC`, `cEG`, `GGM.redF`) and bounded by `K · size^D` with `K`, `D`
absolute, where

  `sizeK p ell t₁ = |paramsWord p| + ell + 2^t₁ + 1`, `sizeG p ell λ' t₁ = sizeK p ell t₁ + λ'`

(`paramsWord p` writes `λ`, the seed and output lengths in unary; `2^t₁ ≥ ell` is the number of
hybrids). The degrees are absolute numerals. The only input that is not proved uniform here is the
**closed handler machine** (`HandlerMachineSpec`): the existing one (`GGMHM.handlerMachine_main`,
constant `GGMHM.hmC`) is built from lookup-table machines `Glue.fixM` / `Glue.randM` (selection,
`gstepM`, `gfinM`) chosen by `Classical.choose` from bare existence statements, so nothing bounds
their cost, and `hmC` is not known to be polynomial (or even bounded by any function) in the
parameters. The results below therefore take a uniform handler-machine specification as a
hypothesis (the open node `Foundations.GGM.handlerMachine_exists_uniform`).

## Main results

* `handlerSpec_of_specs_explicit`, `redKit_of_specs_explicit`: `GGM.handlerSpec_of_specs` and
  `GGM.redKit_of_specs` with the constants as explicit functions (the same proofs);
* `pre_uniform`: the preparation machines with a uniform constant (`GGMPre.preC ≤ K · size^D`);
* `handler_uniform_of`, `redKit_uniform_of`, `reduction_uniform_of`: the chain with uniform
  constants;
* `secure_uniform_of`: Theorem 4.10 with `F`, `D`, `e` chosen before all parameters.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace Foundations.GGMU

open SigabaNeo SigabaNeo.Inline Cslib Foundations Foundations.GGM Foundations.HashSignU

/-! ### Sizes -/

/-- The size of the parameters of the kits: `|paramsWord p| + ell + 2^t₁ + 1`. -/
def sizeK (p : PRG.Params) (ell t1 : ℕ) : ℕ := (PRG.paramsWord p).length + ell + 2 ^ t1 + 1

/-- The size of the parameters of the preparation: `|paramsWord p| + 2^t₁ + 1`. -/
def sizeP (p : PRG.Params) (t1 : ℕ) : ℕ := (PRG.paramsWord p).length + 2 ^ t1 + 1

/-- The size of all the parameters: `|paramsWord p| + ell + 2^t₁ + λ' + 1`. -/
def sizeG (p : PRG.Params) (ell secBits' t1 : ℕ) : ℕ :=
  (PRG.paramsWord p).length + ell + 2 ^ t1 + secBits' + 1

theorem one_le_sizeK (p : PRG.Params) (ell t1 : ℕ) : 1 ≤ sizeK p ell t1 := by
  unfold sizeK; generalize 2 ^ t1 = z; omega
theorem one_le_sizeP (p : PRG.Params) (t1 : ℕ) : 1 ≤ sizeP p t1 := by
  unfold sizeP; generalize 2 ^ t1 = z; omega
theorem one_le_sizeG (p : PRG.Params) (ell secBits' t1 : ℕ) : 1 ≤ sizeG p ell secBits' t1 := by
  unfold sizeG; generalize 2 ^ t1 = z; omega

theorem sizeP_le (p : PRG.Params) (ell t1 : ℕ) : sizeP p t1 ≤ 1 * sizeK p ell t1 ^ 1 := by
  unfold sizeP sizeK; rw [pow_one]; generalize 2 ^ t1 = z; omega

theorem sizeK_le (p : PRG.Params) (ell secBits' t1 : ℕ) :
    sizeK p ell t1 ≤ 1 * sizeG p ell secBits' t1 ^ 1 := by
  unfold sizeK sizeG; rw [pow_one]; generalize 2 ^ t1 = z; omega

theorem len_pw (p : PRG.Params) :
    2 * p.secBits + 2 * p.seedLen + 2 * p.outLen + 3 = (PRG.paramsWord p).length := by
  unfold PRG.paramsWord
  rw [ElGamalR.length_encodeTuple]
  simp [unary]
  omega

theorem t1_le (t1 : ℕ) : t1 ≤ 2 ^ t1 := (Nat.lt_two_pow_self).le

theorem seedLen_le (p : PRG.Params) (ell t1 : ℕ) : p.seedLen ≤ 1 * sizeK p ell t1 ^ 1 := by
  have := len_pw p; unfold sizeK; rw [pow_one]; generalize 2 ^ t1 = z; omega

theorem ell_le (p : PRG.Params) (ell t1 : ℕ) : ell ≤ 1 * sizeK p ell t1 ^ 1 := by
  unfold sizeK; rw [pow_one]; generalize 2 ^ t1 = z; omega

theorem two_t1_le (p : PRG.Params) (ell t1 : ℕ) : 2 ^ t1 ≤ 1 * sizeK p ell t1 ^ 1 := by
  unfold sizeK; rw [pow_one]; generalize 2 ^ t1 = z; omega

/-! ### The explicit constants -/

/-- The bound constant of the encoded states (`encBound ≤ cEG · (N + 1)`). -/
def cEG (p : PRG.Params) (ell t1 : ℕ) : ℕ :=
  2 * 2 ^ t1 + 4 + 4 * p.seedLen + 2 * (2 * entBound p ell + 1) + 6

/-- The constant of `GGM.handlerSpec_of_specs`. -/
def hsC (p : PRG.Params) (ell t1 c₁ d₁ c₂ : ℕ) : ℕ :=
  c₁ * (ell + cEG p ell t1 + c₂ + 1) ^ d₁ + c₁

/-- **`GGM.handlerSpec_of_specs` with explicit constants** (the same proof). -/
theorem handlerSpec_of_specs_explicit (p : PRG.Params) (ell t1 : ℕ) {c₁ d₁ c₂ d₂ : ℕ}
    (hR : RoutineSpec c₁ d₁) (hM : HandlerMachineSpec p ell t1 c₂ d₂) :
    HandlerSpec p ell t1 (hsC p ell t1 c₁ d₁ c₂) ((d₂ + 1) * d₁) := by
  unfold hsC cEG
  set cE := 2 * 2 ^ t1 + 4 + 4 * p.seedLen + 2 * (2 * entBound p ell + 1) + 6
  set K := ell + cE + c₂ + 1
  intro g f hf hfl
  have hMN := fun N => hM g f hf hfl N
  choose M hMlaw hMcost using hMN
  have hRN := fun N => hR ell (encBound p ell t1 N) (M N) encRSt (Good p ell t1 N)
    (fun C st => hO p.seedLen f ell (0, C) st)
    (fun st hs => length_encRSt_le p ell t1 N st hs) (fun C st hC hs => hMlaw N C st hC hs)
  choose m H hruns hlin using hRN
  have hγ : 1 ≤ PRG.cost g := one_le_prgCost g
  -- the common bound
  have hB : ∀ N, ell + encBound p ell t1 N + (M N).cost + 1 ≤
      K * (PRG.cost g * (N + 1)) ^ (d₂ + 1) := by
    intro N
    set Y := PRG.cost g * (N + 1)
    have hY : N + 1 ≤ Y := Nat.le_mul_of_pos_left _ hγ
    have hY1 : 1 ≤ Y := by omega
    have hYp : Y ≤ Y ^ (d₂ + 1) := by
      calc Y = Y ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_mono_exp hY1 (by omega)
    have h1 : 1 ≤ Y ^ (d₂ + 1) := Nat.one_le_pow _ _ hY1
    have h2 : encBound p ell t1 N ≤ cE * Y ^ (d₂ + 1) :=
      (encBound_le p ell t1 N).trans (Nat.mul_le_mul_left _ (hY.trans hYp))
    have h3 : (M N).cost ≤ c₂ * Y ^ (d₂ + 1) :=
      (hMcost N).trans (Nat.mul_le_mul_left _ (pow_mono_exp hY1 (by omega)))
    have h4 : ell + 1 ≤ (ell + 1) * Y ^ (d₂ + 1) := Nat.le_mul_of_pos_right _ h1
    calc ell + encBound p ell t1 N + (M N).cost + 1
        ≤ (ell + 1) * Y ^ (d₂ + 1) + cE * Y ^ (d₂ + 1) + c₂ * Y ^ (d₂ + 1) := by omega
      _ = K * Y ^ (d₂ + 1) := by ring
  have hpow : ∀ N, c₁ * (ell + encBound p ell t1 N + (M N).cost + 1) ^ d₁ ≤
      (c₁ * K ^ d₁ + c₁) * (PRG.cost g * (N + 1)) ^ ((d₂ + 1) * d₁) := by
    intro N
    calc c₁ * (ell + encBound p ell t1 N + (M N).cost + 1) ^ d₁
        ≤ c₁ * (K * (PRG.cost g * (N + 1)) ^ (d₂ + 1)) ^ d₁ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hB N) d₁)
      _ = c₁ * K ^ d₁ * (PRG.cost g * (N + 1)) ^ ((d₂ + 1) * d₁) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (c₁ * K ^ d₁ + c₁) * (PRG.cost g * (N + 1)) ^ ((d₂ + 1) * d₁) :=
          Nat.mul_le_mul_right _ (by omega)
  refine ⟨m, fun N _ => H N, fun N => c₁ * (ell + encBound p ell t1 N + (M N).cost + 1) ^ d₁, 0,
    ?_, hpow, by omega, fun N => (hlin N).trans (hpow N)⟩
  intro N o q st hs
  have h := hruns N q st hs
  have ho : o = 0 := Subsingleton.elim _ _
  subst ho
  show (H N).RunsIn _ _ _
  rw [hO_take p.seedLen f ell 0 q st]
  exact h.mono (by simp)

/-- **`GGM.redKit_of_specs` with explicit constants** (the same proof). -/
theorem redKit_of_specs_explicit (p : PRG.Params) (ell t1 : ℕ) {c₁ d₁ c₂ d₂ : ℕ}
    (hH : HandlerSpec p ell t1 c₁ d₁) (hP : PreSpec p t1 c₂ d₂) :
    ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∃ K : RedKit p ell t1 f, PolyKit p ell t1 f (c₁ + c₂ + cEG p ell t1) (d₁ + d₂ + 1) g K := by
  obtain ⟨Pre, hlaw, hcost⟩ := hP
  unfold cEG
  set cE := 2 * 2 ^ t1 + 4 + 4 * p.seedLen + 2 * (2 * entBound p ell + 1) + 6 with hcE
  intro g f hf hfl
  obtain ⟨m, H, q₀, q₁, hruns, hq0, hq1, hlin⟩ := hH g f hf hfl
  let K : RedKit p ell t1 f :=
    { m := m
      H := H
      enc := encRSt
      q₀ := q₀
      q₁ := q₁
      E := encBound p ell t1
      runs := hruns
      encLen := fun N st hs => length_encRSt_le p ell t1 N st hs
      Pre := Pre
      pre_run := hlaw }
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro N
    set γ := PRG.cost g
    have hγ : 1 ≤ γ := one_le_prgCost g
    set Y := γ * (N + 1)
    have hY : N + 1 ≤ Y := Nat.le_mul_of_pos_left _ hγ
    have hY1 : 1 ≤ Y := by omega
    have h1 : q₀ N ≤ c₁ * Y ^ (d₁ + d₂ + 1) :=
      (hq0 N).trans (Nat.mul_le_mul_left _ (pow_mono_exp hY1 (by omega)))
    have h2 : encBound p ell t1 N ≤ cE * Y ^ (d₁ + d₂ + 1) := by
      have hYp : Y ≤ Y ^ (d₁ + d₂ + 1) := by
        calc Y = Y ^ 1 := (pow_one _).symm
          _ ≤ _ := pow_mono_exp hY1 (by omega)
      calc encBound p ell t1 N ≤ cE * (N + 1) := by
            unfold encBound
            set B' := 2 * entBound p ell + 1
            have h1 : (4 + 2 * B') * N ≤ cE * N := Nat.mul_le_mul_right _ (by omega)
            have h2 : cE * (N + 1) = cE * N + cE := by ring
            have h3 : 4 * N + 2 * (N * B') = (4 + 2 * B') * N := by ring
            omega
        _ ≤ cE * Y ^ (d₁ + d₂ + 1) := Nat.mul_le_mul_left _ (hY.trans hYp)
    calc q₀ N + encBound p ell t1 N ≤ c₁ * Y ^ (d₁ + d₂ + 1) + cE * Y ^ (d₁ + d₂ + 1) :=
          Nat.add_le_add h1 h2
      _ = (c₁ + cE) * Y ^ (d₁ + d₂ + 1) := by ring
      _ ≤ (c₁ + c₂ + cE) * Y ^ (d₁ + d₂ + 1) := Nat.mul_le_mul_right _ (by omega)
  · show q₁ ≤ c₁ + c₂ + cE; omega
  · intro N
    have hγ : 1 ≤ PRG.cost g := one_le_prgCost g
    have hY1 : 1 ≤ PRG.cost g * (N + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc linDescFactor (H N) ≤ c₁ * (PRG.cost g * (N + 1)) ^ d₁ := hlin N
      _ ≤ c₁ * (PRG.cost g * (N + 1)) ^ (d₁ + d₂ + 1) :=
          Nat.mul_le_mul_left _ (pow_mono_exp hY1 (by omega))
      _ ≤ (c₁ + c₂ + cE) * (PRG.cost g * (N + 1)) ^ (d₁ + d₂ + 1) :=
          Nat.mul_le_mul_right _ (by omega)
  · intro t2
    show (Pre t2).cost ≤ (c₁ + c₂ + cE) * (2 ^ t2) ^ (d₁ + d₂ + 1)
    have h2 : 1 ≤ 2 ^ t2 := Nat.one_le_two_pow
    calc (Pre t2).cost ≤ c₂ * (2 ^ t2) ^ d₂ := hcost t2
      _ ≤ c₂ * (2 ^ t2) ^ (d₁ + d₂ + 1) := Nat.mul_le_mul_left _ (pow_mono_exp h2 (by omega))
      _ ≤ (c₁ + c₂ + cE) * (2 ^ t2) ^ (d₁ + d₂ + 1) := Nat.mul_le_mul_right _ (by omega)

/-! ### Monotonicity of the specifications -/

theorem handlerMachineSpec_mono {p : PRG.Params} {ell t1 c c' d : ℕ}
    (h : HandlerMachineSpec p ell t1 c d) (hc : c ≤ c') : HandlerMachineSpec p ell t1 c' d :=
  fun g f hf hfl N => by
    obtain ⟨M, h1, h2⟩ := h g f hf hfl N
    exact ⟨M, h1, h2.trans (Nat.mul_le_mul_right _ hc)⟩

theorem handlerSpec_mono {p : PRG.Params} {ell t1 c c' d : ℕ}
    (h : HandlerSpec p ell t1 c d) (hc : c ≤ c') : HandlerSpec p ell t1 c' d :=
  fun g f hf hfl => by
    obtain ⟨m, H, q₀, q₁, h1, h2, h3, h4⟩ := h g f hf hfl
    exact ⟨m, H, q₀, q₁, h1, fun N => (h2 N).trans (Nat.mul_le_mul_right _ hc), h3.trans hc,
      fun N => (h4 N).trans (Nat.mul_le_mul_right _ hc)⟩

theorem preSpec_mono {p : PRG.Params} {t1 c c' d : ℕ} (h : PreSpec p t1 c d) (hc : c ≤ c') :
    PreSpec p t1 c' d := by
  obtain ⟨Pre, h1, h2⟩ := h
  exact ⟨Pre, h1, fun t2 => (h2 t2).trans (Nat.mul_le_mul_right _ hc)⟩

theorem polyKit_mono {p : PRG.Params} {ell t1 : ℕ} {f : List Bool → List Bool} {c c' d : ℕ}
    {g : Impl PRG.sig} {K : RedKit p ell t1 f} (h : PolyKit p ell t1 f c d g K) (hc : c ≤ c') :
    PolyKit p ell t1 f c' d g K := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun N => (h1 N).trans (Nat.mul_le_mul_right _ hc), h2.trans hc,
    fun N => (h3 N).trans (Nat.mul_le_mul_right _ hc), fun t2 => (h4 t2).trans
      (Nat.mul_le_mul_right _ hc)⟩

/-! ### The chain with uniform constants -/

/-- **The preparation machines** with a uniform constant. -/
theorem pre_uniform : ∃ c D d : ℕ, ∀ (p : PRG.Params) (t1 : ℕ), PreSpec p t1 (c * sizeP p t1 ^ D) d := by
  have hb : ∃ K D : ℕ, ∀ (p : PRG.Params) (t1 : ℕ), GGMPre.preC p t1 ≤ K * sizeP p t1 ^ D := by
    apply Exists.intro; apply Exists.intro
    intro p t1
    have hS := one_le_sizeP p t1
    have hpw := len_pw p
    have ht := t1_le t1
    have h1 : GGMPre.inLenP p ≤ 4 * sizeP p t1 ^ 1 := by
      unfold GGMPre.inLenP sizeP; rw [pow_one]; generalize 2 ^ t1 = z at *; omega
    have h2 : t1 ≤ 1 * sizeP p t1 ^ 1 := by unfold sizeP; rw [pow_one]; generalize 2 ^ t1 = z at *; omega
    have h3 : 2 ^ t1 ≤ 1 * sizeP p t1 ^ 1 := by unfold sizeP; rw [pow_one]; generalize 2 ^ t1 = z at *; omega
    have h4 : p.outLen ≤ 1 * sizeP p t1 ^ 1 := by unfold sizeP; rw [pow_one]; generalize 2 ^ t1 = z at *; omega
    unfold GGMPre.preC GGMPre.alphaP GGMPre.betaP
    repeat' (first | with_reducible assumption | with_reducible exact pv |
      with_reducible apply pb_pow | with_reducible apply pb_mul | with_reducible apply pb_add hS |
      exact pc _)
  obtain ⟨K, D, hK⟩ := hb
  exact ⟨K, D, 2, fun p t1 => preSpec_mono (GGMPre.preSpec p t1) (hK p t1)⟩

/-- **The handler routines** with uniform constants, from uniform closed handler machines. -/
theorem handler_uniform_of {c₁ d₁ : ℕ} (hR : RoutineSpec c₁ d₁)
    (hM : ∃ c D d : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ), p.outLen = 2 * p.seedLen →
      HandlerMachineSpec p ell t1 (c * sizeK p ell t1 ^ D) d) :
    ∃ c D d : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ), p.outLen = 2 * p.seedLen →
      HandlerSpec p ell t1 (c * sizeK p ell t1 ^ D) d := by
  obtain ⟨c₂, D₂, d₂, hM⟩ := hM
  have hb : ∃ K D : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ),
      hsC p ell t1 c₁ d₁ (c₂ * sizeK p ell t1 ^ D₂) ≤ K * sizeK p ell t1 ^ D := by
    apply Exists.intro; apply Exists.intro
    intro p ell t1
    have hS := one_le_sizeK p ell t1
    have h1 := seedLen_le p ell t1
    have h2 := ell_le p ell t1
    have h3 := two_t1_le p ell t1
    unfold hsC cEG entBound
    repeat' (first | with_reducible assumption | with_reducible exact pv |
      with_reducible apply pb_pow | with_reducible apply pb_mul | with_reducible apply pb_add hS |
      exact pc _)
  obtain ⟨K, D, hK⟩ := hb
  exact ⟨K, D, (d₂ + 1) * d₁, fun p ell t1 hn =>
    handlerSpec_mono (handlerSpec_of_specs_explicit p ell t1 hR (hM p ell t1 hn)) (hK p ell t1)⟩

/-- **Polynomial kits** with uniform constants. -/
theorem redKit_uniform_of
    (hH : ∃ c D d : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ), p.outLen = 2 * p.seedLen →
      HandlerSpec p ell t1 (c * sizeK p ell t1 ^ D) d)
    (hP : ∃ c D d : ℕ, ∀ (p : PRG.Params) (t1 : ℕ), PreSpec p t1 (c * sizeP p t1 ^ D) d) :
    ∃ c D d : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ), p.outLen = 2 * p.seedLen →
      ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∃ K : RedKit p ell t1 f, PolyKit p ell t1 f (c * sizeK p ell t1 ^ D) d g K := by
  obtain ⟨c₁, D₁, d₁, hH⟩ := hH
  obtain ⟨c₂, D₂, d₂, hP⟩ := hP
  have hb : ∃ K D : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ),
      c₁ * sizeK p ell t1 ^ D₁ + c₂ * sizeP p t1 ^ D₂ + cEG p ell t1 ≤ K * sizeK p ell t1 ^ D := by
    apply Exists.intro; apply Exists.intro
    intro p ell t1
    have hS := one_le_sizeK p ell t1
    have h1 := seedLen_le p ell t1
    have h2 := ell_le p ell t1
    have h3 := two_t1_le p ell t1
    have h4 := sizeP_le p ell t1
    unfold cEG entBound
    repeat' (first | with_reducible assumption | with_reducible exact pv |
      with_reducible apply pb_pow | with_reducible apply pb_mul | with_reducible apply pb_add hS |
      exact pc _)
  obtain ⟨K, D, hK⟩ := hb
  refine ⟨K, D, d₁ + d₂ + 1, fun p ell t1 hn g f hf hfl => ?_⟩
  obtain ⟨Kit, hKit⟩ := redKit_of_specs_explicit p ell t1 (hH p ell t1 hn) (hP p t1) g f hf hfl
  exact ⟨Kit, polyKit_mono hKit (hK p ell t1)⟩

theorem fixFactor_le (l : ℕ) : fixFactor l ≤ (l + 2) * (l + 3) := by
  unfold fixFactor
  have : Nat.size (l + 2) ≤ l + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  exact Nat.mul_le_mul_left _ (by omega)

/-- **Theorem 4.10's reduction** with uniform constants. -/
theorem reduction_uniform_of
    (hK : ∃ c D d : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ), p.outLen = 2 * p.seedLen →
      ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∃ K : RedKit p ell t1 f, PolyKit p ell t1 f (c * sizeK p ell t1 ^ D) d g K) :
    ∃ F D e : ℕ, ∀ (p : PRG.Params) (ell secBits' t1 : ℕ), p.outLen = 2 * p.seedLen →
      ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∀ A : Machine 1, ∃ B : Machine,
        ReductionLaw p ell secBits' t1 (Nat.log 2 A.time + 1) f A B ∧
          B.cost ≤ F * sizeG p ell secBits' t1 ^ D * (PRG.cost g * A.cost) ^ e := by
  obtain ⟨c, D₀, d, hK⟩ := hK
  have hb : ∃ K D : ℕ, ∀ (p : PRG.Params) (ell secBits' t1 : ℕ),
      redF p ell secBits' (c * sizeK p ell t1 ^ D₀) d GGMExt.extKit ≤
        K * sizeG p ell secBits' t1 ^ D := by
    apply Exists.intro; apply Exists.intro
    intro p ell secBits' t1
    have hS := one_le_sizeG p ell secBits' t1
    have h1 := sizeK_le p ell secBits' t1
    have hpw := len_pw p
    have hw : (w0 p ell secBits').length + 2 ≤ 12 * sizeG p ell secBits' t1 ^ 1 := by
      unfold w0 PRF.paramsWord prfParams sizeG
      rw [ElGamalR.length_encodeTuple, pow_one]
      simp [unary]
      generalize 2 ^ t1 = z at *
      omega
    have hfix : fixFactor (w0 p ell secBits').length ≤
        ((w0 p ell secBits').length + 2) * ((w0 p ell secBits').length + 2 + 1) :=
      fixFactor_le _
    have hw' : (w0 p ell secBits').length + 2 + 1 ≤ 13 * sizeG p ell secBits' t1 ^ 1 := by
      rw [pow_one] at hw ⊢; omega
    have h2 : p.seedLen ≤ 1 * sizeG p ell secBits' t1 ^ 1 := by
      unfold sizeG; rw [pow_one]; generalize 2 ^ t1 = z at *; omega
    have hf : fixFactor (w0 p ell secBits').length ≤ (12 * 13) * sizeG p ell secBits' t1 ^ (1 + 1) :=
      hfix.trans (pb_mul hw hw')
    unfold redF kInl kExt
    repeat' (first | with_reducible assumption | with_reducible exact pv |
      with_reducible apply pb_pow | with_reducible apply pb_mul | with_reducible apply pb_add hS |
      exact pc _)
  obtain ⟨F, D, hF⟩ := hb
  refine ⟨F, D, 4 * d + 4, fun p ell secBits' t1 hn g f hf hfl A => ?_⟩
  obtain ⟨Kit, hKit⟩ := hK p ell t1 hn g f hf hfl
  have hn' : p.outLen = p.seedLen + p.seedLen := by omega
  have hfl' : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.seedLen + p.seedLen :=
    fun s hs => (hfl s hs).trans hn'
  exact ⟨redB p ell secBits' t1 f Kit GGMExt.extKit A,
    reductionLaw_redB p ell secBits' t1 f hn' hfl' Kit GGMExt.extKit A,
    (cost_redB_le p ell secBits' t1 f _ d g Kit GGMExt.extKit hKit A).trans
      (Nat.mul_le_mul_right _ (hF p ell secBits' t1))⟩

/-- **Theorem 4.10 with uniform constants**, from a uniform reduction. -/
theorem secure_uniform_of
    (hred : ∃ F D e : ℕ, ∀ (p : PRG.Params) (ell secBits' t1 : ℕ), p.outLen = 2 * p.seedLen →
      ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∀ A : Machine 1, ∃ B : Machine,
        ReductionLaw p ell secBits' t1 (Nat.log 2 A.time + 1) f A B ∧
          B.cost ≤ F * sizeG p ell secBits' t1 ^ D * (PRG.cost g * A.cost) ^ e) :
    ∃ F D e : ℕ, ∀ (p : PRG.Params) (ell secBits' t1 : ℕ), p.outLen = 2 * p.seedLen →
      ell ≤ 2 ^ t1 →
      ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      PRG.WellFormed p g →
      ∃ impl : Impl PRF.sig,
        IsGGM p ell secBits' f impl ∧
        PRF.cost impl ≤ ggmC p ell secBits' * PRG.cost g ^ 6 ∧
        PRF.WellFormed (prfParams p ell secBits') impl ∧
        (PRG.Secure p g →
          2 ^ ((e + 2) * secBits' + 2 * t1 + 2) *
              (F * sizeG p ell secBits' t1 ^ D * PRG.cost g ^ e) ≤ 2 ^ p.secBits →
          PRF.Secure (prfParams p ell secBits') impl) := by
  obtain ⟨F, D, e, hFe⟩ := hred
  refine ⟨F, D, e, fun p ell secBits' t1 hn hell g f hf hw => ?_⟩
  have hfl := PRGPar.length_of_wellFormed hf hw
  obtain ⟨h1, h2, h3⟩ := ggmImpl_spec p ell secBits' g f hn hf hfl
  refine ⟨ggmImpl p ell secBits' g, h1, h3, h2, fun hsec hpar =>
    secure_of_reductionLaw p ell secBits' t1 e _ hn hell g f hf hfl hsec _ h1 (fun A => ?_) hpar⟩
  obtain ⟨B, hB, hc⟩ := hFe p ell secBits' t1 hn g f hf hfl A
  exact ⟨B, hB, hc.trans (le_of_eq (by ring))⟩

end Foundations.GGMU
