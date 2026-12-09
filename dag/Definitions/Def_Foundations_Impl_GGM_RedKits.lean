import Definitions.Def_Foundations_Impl_GGM_RedOracle
import Definitions.Def_Foundations_StreamCipher_Reduction
import Definitions.Def_Foundations_Lamport_Reduction

/-!
# The GGM reduction (Theorem 4.10) as an explicit machine, from kits

Boneh–Shoup (v0.6), proof of Theorem 4.10 (pp. 149–151). This file builds the PRG adversary `B`
of the reduction law `GGM.ReductionLaw` (`Def_Foundations_Impl_GGM_Hybrid`) from a PRF adversary
`A : Machine 1` and two kits (structures with a specification), and proves the statement of the
open node `Foundations.GGM.reduction_exists` from polynomial kits (`reduction_of_kits`).

## The machine

With `t₂ = ⌊log₂ A.time⌋ + 1` and the capacity `N = 2^{t₂} > A.time`,

  `B = Pre t₂ ⨟ (Inl ⨟ Ext (A.time + 2 + 2 E(N)))`   (`Machine.andThenLin`)

* `Pre t₂` (`RedKit.Pre`) reads the challenge `PRG.challengeWord p r`, draws `ω ← {0, …, 2^{t₁}−1}`
  and `i ← {0, …, 2^{t₂}−1}` (`NumberKit.expSampler`) and outputs the encoded state
  `enc (init ω i r N)` (`Def_Foundations_Impl_GGM_RedOracle`);
* `Inl = A.inlineOracleInit H w₀ E(N) (q₀(N) + q₁) n` is the core's oracle inlining of `A` on the
  parameters `w₀` of the PRF, its queries answered by the handler routine `H` (`RedKit.H`) that
  realizes the simulated challenger `hO` on the encoded states; it outputs `pairOut o (enc s)`;
* `Ext` (`ExtractKit`) outputs `o` from `pairOut o u`.

`reductionLaw_redB`: `B` has the law `ReductionLaw p ℓ λ' t₁ t₂ f A` (by `run_inlineOracleInitP`,
`runWith_hO_out` and `redLaw_eq_init`).

## Kits

* `RedKit p ℓ t₁ f`: an encoding `enc` of the states `RSt`; handler routines `H N` (one per
  capacity `N`, since a machine has a fixed clock) with
  `RunsIn (q₀ N + q₁ |q|)` for `hO` on every state of `Good p ℓ t₁ N` (the reachable states:
  `ω < 2^{t₁}`, `i < N`, `|r| = 2n`, capacity `N`, at most `N` table entries with keys of the level's
  length and values of `n` (seeds) or `2n` (pairs) bits), `|enc s| ≤ E N` there; and the
  preparation machines `Pre t₂` with the law above.
* `ExtractKit`: machines `M k` with `M k (pairOut o u) = o` for `|pairOut o u| ≤ k`, time quadratic
  in `k`, bounded description length.

**Polynomial kits** (the hypotheses of `reduction_of_kits`; the extraction kit is
`GGMExt.extKit` of `Def_Foundations_Impl_GGM_Extract`, the reduction kit is the theorem node
`Foundations.GGM.redKit_exists`, refined in `Def_Foundations_Impl_GGM_RedEnc`): there are `c, d` such
that for every `g` computing `f` there is a `RedKit` with `q₀ N + E N ≤ c (cost g · (N + 1))^d`,
`q₁ ≤ c`, `linDescFactor (H N) ≤ c (cost g · (N + 1))^d` and `cost (Pre t₂) ≤ c · (2^{t₂})^d`; and an extraction kit
with time `≤ c₁ (k + 1)² + c₀`.

**Cost** (`cost_redB_le`): `cost B ≤ F · (cost g · cost A)^{4d+4}` with `F` depending only on the
parameters and the kits (`2^{t₂} ≤ 2 · cost A`, `N + 1 ≤ 3 · cost A`).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.GGM

open SigabaNeo SigabaNeo.Inline Cslib
open scoped ENNReal

/-! ### The reachable states -/

/-- **The reachable states** with the capacity `N`. -/
def Good (p : PRG.Params) (ell t1 N : ℕ) (st : RSt) : Prop :=
  st.w < 2 ^ t1 ∧ st.i < N ∧ st.r.length = p.seedLen + p.seedLen ∧ st.cap = N ∧
    st.T.length ≤ N ∧ ∀ e ∈ st.T, e.1.length = lev ell st ∧
      e.2.2.length = (if e.2.1 then p.seedLen else p.seedLen + p.seedLen)

theorem init_good (p : PRG.Params) (ell t1 N ω i : ℕ) (r : List Bool) (hω : ω < 2 ^ t1)
    (hi : i < N) (hr : r.length = p.seedLen + p.seedLen) : Good p ell t1 N (init ω i r N) :=
  ⟨hω, hi, hr, rfl, by simp [init], by simp [init]⟩

theorem lev_le (ell : ℕ) (st : RSt) : lev ell st ≤ ell := by
  unfold lev; split_ifs <;> omega

theorem length_ansV (n : ℕ) (f : List Bool → List Bool)
    (hfl : ∀ s : List Bool, s.length = n → (f s).length = n + n) (j : ℕ)
    (v : Bool × List Bool) (hv : v.2.length = if v.1 then n else n + n) (x : List Bool) :
    (ansV n f j v x).length = n := by
  rcases v with ⟨b, w⟩
  cases b
  · simp only [Bool.false_eq_true, ite_false] at hv
    exact length_gstar n f hfl _ _ (length_halfW n _ w hv)
  · simp only [ite_true] at hv
    exact length_gstar n f hfl _ _ hv

theorem selV_len (n ell : ℕ) (st : RSt) (hr : st.r.length = n + n) (c : ℕ) :
    ∀ v ∈ (selV n ell st c).support, v.2.length = if v.1 then n else n + n := by
  intro v hv
  unfold selV at hv
  split_ifs at hv
  · obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
    exact BitString.length_of_mem_support_uniformList hs
  · obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
    exact BitString.length_of_mem_support_uniformList hs
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hv; subst hv; simpa using hr
  · obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
    exact BitString.length_of_mem_support_uniformList hs

/-- **The reachable states are closed** under the simulated challenger, whose answers have at
most `n` bits. -/
theorem hO_good (p : PRG.Params) (ell t1 N : ℕ) (f : List Bool → List Bool)
    (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.seedLen + p.seedLen)
    (q : Fin 1 × List Bool) (st : RSt) (hs : Good p ell t1 N st) :
    ∀ y ∈ (hO p.seedLen f ell q st).support, Good p ell t1 N y.2 ∧ y.1.length ≤ p.seedLen := by
  obtain ⟨hw, hi, hr, hc, hT, he⟩ := hs
  intro y hy
  unfold hO at hy
  by_cases hq : q.2.length = ell
  · rw [if_pos hq] at hy
    cases hl : lookV st.T (q.2.take (lev ell st)) with
    | some v =>
      simp only [hl] at hy
      rw [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy
      refine ⟨⟨hw, hi, hr, hc, hT, he⟩, ?_⟩
      rw [length_ansV _ f hfl _ v (he _ (lookV_mem hl)).2]
    | none =>
      simp only [hl] at hy
      by_cases hcap : st.T.length < st.cap
      · rw [if_pos hcap] at hy
        obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
        have hvl := selV_len p.seedLen ell st hr _ v hv
        refine ⟨⟨hw, hi, hr, hc, ?_, ?_⟩, ?_⟩
        · simp only [List.length_append, List.length_singleton]; omega
        · intro e hm
          rcases List.mem_append.mp hm with hm | hm
          · exact he e hm
          · rw [List.mem_singleton.mp hm]
            refine ⟨?_, hvl⟩
            simp only [List.length_take, hq]
            have := lev_le ell st
            show min (lev ell st) ell = lev ell { st with T := _ }
            rw [Nat.min_eq_left this]
            rfl
        · rw [length_ansV _ f hfl _ v hvl]
      · rw [if_neg hcap] at hy
        rw [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy
        exact ⟨⟨hw, hi, hr, hc, hT, he⟩, by simp⟩
  · rw [if_neg hq] at hy
    rw [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy
    exact ⟨⟨hw, hi, hr, hc, hT, he⟩, by simp⟩

/-! ### The kits -/

/-- **The reduction kit**: an encoding of the states, the handler routine of the simulated
challenger and the preparation machines. -/
structure RedKit (p : PRG.Params) (ell t1 : ℕ) (f : List Bool → List Bool) where
  /-- The number of work tapes of the handler for the capacity `N` (beyond the three of the
  inlining layout). -/
  m : ℕ → ℕ
  /-- The handler routine for the capacity `N`. -/
  H : (N : ℕ) → Fin 1 → Routine (m N + 3)
  /-- The encoding of the states. -/
  enc : RSt → List Bool
  /-- The constant part of the halting bound, for the capacity `N`. -/
  q₀ : ℕ → ℕ
  /-- The slope of the halting bound in the query length. -/
  q₁ : ℕ
  /-- The bound on the encoded states, for the capacity `N`. -/
  E : ℕ → ℕ
  /-- The handler realizes the simulated challenger. -/
  runs : ∀ N o q st, Good p ell t1 N st →
    (H N o).RunsIn (q₀ N + q₁ * q.length) (layout q [] (enc st))
      ((hO p.seedLen f ell (o, q) st).map (fun x => layout q x.1 (enc x.2)))
  /-- The bound on the encoded states. -/
  encLen : ∀ N st, Good p ell t1 N st → (enc st).length ≤ E N
  /-- The preparation machines. -/
  Pre : ℕ → Machine
  /-- The law of the preparation. -/
  pre_run : ∀ t2 r, r.length = p.outLen →
    (Pre t2).run (PRG.challengeWord p r) =
      (NumberKit.expSampler (2 ^ t1) t1).bind fun ω =>
        (NumberKit.expSampler (2 ^ t2) t2).bind fun i => PMF.pure (enc (init ω i r (2 ^ t2)))

/-- **The extraction kit**: `M k` outputs `o` from `pairOut o u` (inputs of at most `k` bits), in
time quadratic in `k`, with a bounded description length. -/
structure ExtractKit where
  /-- The machine for inputs of at most `k` bits. -/
  M : ℕ → Machine
  /-- The constant part of the clock. -/
  c₀ : ℕ
  /-- The slope of the clock. -/
  c₁ : ℕ
  /-- The bound on the description length. -/
  D : ℕ
  /-- The output law. -/
  law : ∀ k o u, (pairOut o u).length ≤ k → (M k).run (pairOut o u) = PMF.pure o
  /-- The clock. -/
  time_le : ∀ k, (M k).time ≤ c₁ * ((k + 1) * (k + 1)) + c₀
  /-- The description length. -/
  descLen_le : ∀ k, (M k).descLen ≤ D

/-! ### The machine `B` -/

variable (p : PRG.Params) (ell secBits' t1 : ℕ) (f : List Bool → List Bool)

/-- The parameters of `A`: the parameter word of the PRF. -/
def w0 : List Bool := PRF.paramsWord (prfParams p ell secBits')

/-- The position bits: `t₂ = ⌊log₂ A.time⌋ + 1`. -/
def t2Of (A : Machine 1) : ℕ := Nat.log 2 A.time + 1

/-- The capacity: `N = 2^{t₂}`. -/
def capOf (A : Machine 1) : ℕ := 2 ^ t2Of A

/-- The inlined machine. -/
noncomputable def inlB (K : RedKit p ell t1 f) (A : Machine 1) : Machine :=
  A.inlineOracleInit (K.H (capOf A)) (w0 p ell secBits') (K.E (capOf A)) (K.q₀ (capOf A) + K.q₁ * 1)
    p.seedLen

/-- The bound on the inputs of the extraction. -/
def extLen (K : RedKit p ell t1 f) (A : Machine 1) : ℕ := A.time + 2 + 2 * K.E (capOf A)

/-- **The PRG adversary `B`** built from `A`. -/
noncomputable def redB (K : RedKit p ell t1 f) (X : ExtractKit) (A : Machine 1) : Machine :=
  (K.Pre (t2Of A)).andThenLin ((inlB p ell secBits' t1 f K A).andThenLin (X.M (extLen p ell t1 f K A)))

theorem time_lt_capOf (A : Machine 1) : A.time < capOf A :=
  Nat.lt_pow_succ_log_self (by norm_num) A.time

/-- The handler kit gives the per-query handlers of the inlining kit. -/
theorem handlesP_of_kit (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.seedLen + p.seedLen)
    (K : RedKit p ell t1 f) (A : Machine 1) (N : ℕ) :
    HandlesP A (K.H N) (hO p.seedLen f ell) K.enc (Good p ell t1 N) (K.q₀ N) K.q₁ p.seedLen where
  runs o b s _ hs := K.runs N o b s hs
  inv o b s _ hs y hy := hO_good p ell t1 N f hfl (o, b) s hs y hy

theorem lt_of_mem_expSampler {q t x : ℕ} (hq : 0 < q) (hx : x ∈ (NumberKit.expSampler q t).support) :
    x < q := by
  unfold NumberKit.expSampler at hx
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  exact Nat.mod_lt _ hq

/-- The extraction after the inlined machine gives `A`'s output. -/
theorem run_inlExt (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.seedLen + p.seedLen)
    (K : RedKit p ell t1 f) (X : ExtractKit) (A : Machine 1) (s0 : RSt)
    (hs0 : Good p ell t1 (capOf A) s0) :
    ((inlB p ell secBits' t1 f K A).andThenLin (X.M (extLen p ell t1 f K A))).run (K.enc s0) =
      (A.runWith (hO p.seedLen f ell) (w0 p ell secBits') s0).map Prod.fst := by
  rw [Machine.run_andThenLin, inlB, Machine.run_inlineOracleInitP A (K.H (capOf A)) (w0 p ell secBits')
    (hO p.seedLen f ell) K.enc (Good p ell t1 (capOf A)) (K.E (capOf A)) (K.q₀ (capOf A)) K.q₁ p.seedLen
    (handlesP_of_kit p ell t1 f hfl K A (capOf A)) (K.encLen (capOf A)) s0 hs0 _ rfl, PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  have hgood := (final_mono (hO p.seedLen f ell) (fun _ => 0) (Good p ell t1 (capOf A))
    (fun q s hs y hy => ⟨(hO_good p ell t1 (capOf A) f hfl q s hs y hy).1, by simp⟩) A _ s0 hs0 x hx).1
  have ho := StreamCipher.length_output_le A (hO p.seedLen f ell) (w0 p ell secBits') s0 x hx
  have hu := K.encLen (capOf A) x.2 hgood
  simp only [Function.comp_apply]
  refine X.law _ _ _ ?_
  rw [LamportR.length_pairOut, extLen]
  omega

/-- **The reduction law of `B`.** -/
theorem reductionLaw_redB (hn : p.outLen = p.seedLen + p.seedLen)
    (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.seedLen + p.seedLen)
    (K : RedKit p ell t1 f) (X : ExtractKit) (A : Machine 1) :
    ReductionLaw p ell secBits' t1 (Nat.log 2 A.time + 1) f A (redB p ell secBits' t1 f K X A) := by
  intro r hr
  have hNt : A.time < capOf A := time_lt_capOf A
  rw [show Nat.log 2 A.time + 1 = t2Of A from rfl]
  unfold redB
  rw [Machine.run_andThenLin, K.pre_run _ r hr,
    redLaw_eq_init ell p secBits' t1 (t2Of A) f A r (capOf A) hNt]
  simp only [PMF.bind_bind, PMF.pure_bind]
  apply Probability.PMF.bind_congr_on_support
  intro ω hω
  apply Probability.PMF.bind_congr_on_support
  intro i hi
  exact run_inlExt p ell secBits' t1 f hfl K X A _ (init_good p ell t1 _ ω i r
    (lt_of_mem_expSampler (Nat.two_pow_pos t1) hω) (lt_of_mem_expSampler (Nat.two_pow_pos _) hi)
    (hr.trans hn))

/-! ### The cost of `B` -/

/-- **Polynomial kits**: the halting bound and the bound on the encoded states are polynomial in
`cost g · (N + 1)`, the slope is bounded, the description factor of the handler is polynomial in
`cost g`, and the preparation is polynomial in `2^{t₂}`. -/
def PolyKit (c d : ℕ) (g : Impl PRG.sig) (K : RedKit p ell t1 f) : Prop :=
  (∀ N, K.q₀ N + K.E N ≤ c * (PRG.cost g * (N + 1)) ^ d) ∧ K.q₁ ≤ c ∧
    (∀ N, linDescFactor (K.H N) ≤ c * (PRG.cost g * (N + 1)) ^ d) ∧ ∀ t2, (K.Pre t2).cost ≤ c * (2 ^ t2) ^ d

/-- The factor of the inlined machine. -/
def kInl (c d : ℕ) : ℕ :=
  10 * (c * 3 ^ d) * fixFactor (w0 p ell secBits').length + 4 * c * 3 ^ d + c + 2 * p.seedLen + 42

/-- The factor of the extraction. -/
def kExt (c d : ℕ) (X : ExtractKit) : ℕ :=
  X.c₁ * ((4 + 2 * c * 3 ^ d) * (4 + 2 * c * 3 ^ d)) + X.c₀ + X.D

/-- **The factor of the reduction.** -/
def redF (c d : ℕ) (X : ExtractKit) : ℕ :=
  500000 * 500000 * (c * 2 ^ d) * kInl p ell secBits' c d * kExt c d X

theorem one_le_prgCost (g : Impl PRG.sig) : 1 ≤ PRG.cost g := Machine.one_le_cost _

/-- **The cost of `B`**: `cost B ≤ redF · (cost g · cost A)^{4d + 4}`. -/
theorem cost_redB_le (c d : ℕ) (g : Impl PRG.sig) (K : RedKit p ell t1 f) (X : ExtractKit)
    (hK : PolyKit p ell t1 f c d g K) (A : Machine 1) :
    (redB p ell secBits' t1 f K X A).cost ≤
      redF p ell secBits' c d X * (PRG.cost g * A.cost) ^ (4 * d + 4) := by
  obtain ⟨hqE, hq1, hlin, hpre⟩ := hK
  set a := A.cost with ha
  set γ := PRG.cost g with hγ
  set Xv := γ * a with hXv
  set N := capOf A with hN
  have ha1 : 1 ≤ a := A.one_le_cost
  have hγ1 : 1 ≤ γ := one_le_prgCost g
  have haX : a ≤ Xv := by rw [hXv]; exact Nat.le_mul_of_pos_left a hγ1
  have hγX : γ ≤ Xv := by rw [hXv]; exact Nat.le_mul_of_pos_right γ ha1
  have hX1 : 1 ≤ Xv := ha1.trans haX
  have hTa : A.time ≤ a := by rw [ha]; unfold Machine.cost; omega
  obtain ⟨-, hNa⟩ := log_bounds A.time a ha1 hTa
  have hNa' : N ≤ 2 * a := hNa
  set Z := Xv ^ (d + 1) with hZ
  have hYZ : Xv ^ d ≤ Z := Nat.pow_le_pow_right hX1 (Nat.le_succ d)
  have hY1 : 1 ≤ Xv ^ d := Nat.one_le_pow _ _ hX1
  have hXZ : Xv ≤ Z := by
    calc Xv = Xv ^ 1 := (pow_one _).symm
      _ ≤ Z := Nat.pow_le_pow_right hX1 (by omega)
  -- the preparation
  have hP : (K.Pre (t2Of A)).cost ≤ c * 2 ^ d * Z := by
    calc (K.Pre (t2Of A)).cost ≤ c * (2 ^ t2Of A) ^ d := hpre _
      _ ≤ c * (2 * Xv) ^ d := by
          gcongr
          exact hNa'.trans (by omega)
      _ = c * 2 ^ d * Xv ^ d := by rw [mul_pow]; ring
      _ ≤ c * 2 ^ d * Z := by gcongr
  -- the halting bound and the states
  have hQE : K.q₀ N + K.E N ≤ c * 3 ^ d * Xv ^ d := by
    calc K.q₀ N + K.E N ≤ c * (γ * (N + 1)) ^ d := hqE N
      _ ≤ c * (3 * Xv) ^ d := by
          refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ d)
          calc γ * (N + 1) ≤ γ * (3 * a) := Nat.mul_le_mul_left _ (by omega)
            _ = 3 * Xv := by rw [hXv]; ring
      _ = c * 3 ^ d * Xv ^ d := by rw [mul_pow]; ring
  have hL : linDescFactor (K.H N) ≤ c * 3 ^ d * Xv ^ d := by
    calc linDescFactor (K.H N) ≤ c * (γ * (N + 1)) ^ d := hlin N
      _ ≤ c * (3 * Xv) ^ d := by
          refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ d)
          calc γ * (N + 1) ≤ γ * (3 * a) := Nat.mul_le_mul_left _ (by omega)
            _ = 3 * Xv := by rw [hXv]; ring
      _ = c * 3 ^ d * Xv ^ d := by rw [mul_pow]; ring
  -- the inlined machine
  have hI : (inlB p ell secBits' t1 f K A).cost ≤ kInl p ell secBits' c d * Z := by
    have h1 := A.cost_inlineOracleInitP_le (K.H N) (w0 p ell secBits') (K.E N) (K.q₀ N) K.q₁
      p.seedLen
    have h2 : initFactorP (K.H N) (K.q₀ N) K.q₁ p.seedLen (w0 p ell secBits').length (K.E N) ≤
        kInl p ell secBits' c d * Xv ^ d := by
      unfold initFactorP initFactor kInl
      set FF := fixFactor (w0 p ell secBits').length
      have e1 : 10 * linDescFactor (K.H N) * FF ≤ 10 * (c * 3 ^ d) * FF * Xv ^ d := by
        calc 10 * linDescFactor (K.H N) * FF ≤ 10 * (c * 3 ^ d * Xv ^ d) * FF := by gcongr
          _ = 10 * (c * 3 ^ d) * FF * Xv ^ d := by ring
      have e2 : K.q₀ N + 4 * K.E N ≤ 4 * c * 3 ^ d * Xv ^ d := by
        calc K.q₀ N + 4 * K.E N ≤ 4 * (K.q₀ N + K.E N) := by omega
          _ ≤ 4 * (c * 3 ^ d * Xv ^ d) := by gcongr
          _ = 4 * c * 3 ^ d * Xv ^ d := by ring
      have e3 : c + 2 * p.seedLen + 42 ≤ (c + 2 * p.seedLen + 42) * Xv ^ d :=
        Nat.le_mul_of_pos_right _ hY1
      have e4 : (10 * (c * 3 ^ d) * FF + 4 * c * 3 ^ d + c + 2 * p.seedLen + 42) * Xv ^ d =
          10 * (c * 3 ^ d) * FF * Xv ^ d + 4 * c * 3 ^ d * Xv ^ d + (c + 2 * p.seedLen + 42) * Xv ^ d := by
        ring
      rw [e4]
      omega
    calc (inlB p ell secBits' t1 f K A).cost
        ≤ initFactorP (K.H N) (K.q₀ N) K.q₁ p.seedLen (w0 p ell secBits').length (K.E N) * a := h1
      _ ≤ kInl p ell secBits' c d * Xv ^ d * Xv := by gcongr
      _ = kInl p ell secBits' c d * Z := by rw [hZ, pow_succ]; ring
  -- the extraction
  have hZ1 : 1 ≤ Z := hY1.trans hYZ
  have hE : (X.M (extLen p ell t1 f K A)).cost ≤ kExt c d X * (Z * Z) := by
    have ht := X.time_le (extLen p ell t1 f K A)
    have hd := X.descLen_le (extLen p ell t1 f K A)
    set K' := 4 + 2 * c * 3 ^ d with hK'
    have hk : extLen p ell t1 f K A + 1 ≤ K' * Z := by
      unfold extLen
      have : K.E N ≤ c * 3 ^ d * Xv ^ d := le_trans (Nat.le_add_left _ _) hQE
      have h3 : 2 * K.E N ≤ 2 * c * 3 ^ d * Z := by
        calc 2 * K.E N ≤ 2 * (c * 3 ^ d * Xv ^ d) := by gcongr
          _ ≤ 2 * (c * 3 ^ d * Z) := by gcongr
          _ = 2 * c * 3 ^ d * Z := by ring
      have h4 : A.time + 3 ≤ 4 * Z := by
        have : a ≤ Z := haX.trans hXZ
        omega
      calc A.time + 2 + 2 * K.E N + 1 ≤ 4 * Z + 2 * c * 3 ^ d * Z := by omega
        _ = K' * Z := by rw [hK']; ring
    have hk2 : (extLen p ell t1 f K A + 1) * (extLen p ell t1 f K A + 1) ≤ (K' * K') * (Z * Z) := by
      calc (extLen p ell t1 f K A + 1) * (extLen p ell t1 f K A + 1) ≤ (K' * Z) * (K' * Z) :=
            Nat.mul_le_mul hk hk
        _ = (K' * K') * (Z * Z) := by ring
    have hZZ : 1 ≤ Z * Z := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc (X.M (extLen p ell t1 f K A)).cost
        = (X.M (extLen p ell t1 f K A)).time + (X.M (extLen p ell t1 f K A)).descLen := rfl
      _ ≤ X.c₁ * ((K' * K') * (Z * Z)) + X.c₀ + X.D := by
          have : X.c₁ * ((extLen p ell t1 f K A + 1) * (extLen p ell t1 f K A + 1)) ≤
              X.c₁ * ((K' * K') * (Z * Z)) := Nat.mul_le_mul_left _ hk2
          omega
      _ ≤ X.c₁ * ((K' * K') * (Z * Z)) + X.c₀ * (Z * Z) + X.D * (Z * Z) := by
          have h1 : X.c₀ ≤ X.c₀ * (Z * Z) := Nat.le_mul_of_pos_right _ hZZ
          have h2 : X.D ≤ X.D * (Z * Z) := Nat.le_mul_of_pos_right _ hZZ
          omega
      _ = kExt c d X * (Z * Z) := by unfold kExt; rw [hK']; ring
  -- the compositions
  have hc1 := Machine.cost_andThenLin_le_mul (inlB p ell secBits' t1 f K A)
    (X.M (extLen p ell t1 f K A))
  have hc2 := Machine.cost_andThenLin_le_mul (K.Pre (t2Of A))
    ((inlB p ell secBits' t1 f K A).andThenLin (X.M (extLen p ell t1 f K A)))
  calc (redB p ell secBits' t1 f K X A).cost
      ≤ 500000 * (K.Pre (t2Of A)).cost *
          ((inlB p ell secBits' t1 f K A).andThenLin (X.M (extLen p ell t1 f K A))).cost := hc2
    _ ≤ 500000 * (c * 2 ^ d * Z) *
          (500000 * (kInl p ell secBits' c d * Z) * (kExt c d X * (Z * Z))) := by
        gcongr
        exact hc1.trans (by gcongr)
    _ = redF p ell secBits' c d X * Z ^ 4 := by unfold redF; ring
    _ = redF p ell secBits' c d X * Xv ^ (4 * d + 4) := by
        rw [hZ, ← pow_mul]; ring_nf

/-! ### Theorem 4.10's reduction from polynomial kits -/

/-- **The statement of `Foundations.GGM.reduction_exists`, from polynomial kits.** -/
theorem reduction_of_kits (hn : p.outLen = 2 * p.seedLen) (X : ExtractKit)
    (hK : ∃ c d : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∃ K : RedKit p ell t1 f, PolyKit p ell t1 f c d g K) :
    ∃ F e : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∀ A : Machine 1, ∃ B : Machine,
        ReductionLaw p ell secBits' t1 (Nat.log 2 A.time + 1) f A B ∧
          B.cost ≤ F * (PRG.cost g * A.cost) ^ e := by
  obtain ⟨c, d, hcd⟩ := hK
  refine ⟨redF p ell secBits' c d X, 4 * d + 4, fun g f hf hfl A => ?_⟩
  obtain ⟨K, hPK⟩ := hcd g f hf hfl
  have hn' : p.outLen = p.seedLen + p.seedLen := by omega
  have hfl' : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.seedLen + p.seedLen :=
    fun s hs => (hfl s hs).trans hn'
  exact ⟨redB p ell secBits' t1 f K X A, reductionLaw_redB p ell secBits' t1 f hn' hfl' K X A,
    cost_redB_le p ell secBits' t1 f c d g K X hPK A⟩

end Foundations.GGM
