import Definitions.Def_Foundations_Impl_GGM_Lazy

/-!
# The GGM construction (Theorem 4.10): the reduction law, the hybrid argument and the bound

Boneh–Shoup (v0.6), Section 4.6, Theorem 4.10 (p. 148) and its proof (pp. 149–151), for the
primitives `Foundations.PRG` (with `p.outLen = 2 · p.seedLen`) and `Foundations.PRF`
(`prfParams p ℓ λ'`). The laws of the construction and the level hybrids are in
`Def_Foundations_Impl_GGM`, the lazy table challengers in `Def_Foundations_Impl_GGM_Lazy`.

## The adversary `B` (`ReductionLaw`)

The book composes two reductions: `B'` against the `Q`-wise parallel composition `G'` (level
hybrid), then `B` against `G` (Theorem 3.2, position hybrid). Here the two hybrids are merged
into one adversary of `G` that receives **one** challenge `r ∈ {0,1}^{2n}`:

* it draws the level `ω ← {0, …, 2^{t₁} − 1}` and the position `i ← {0, …, 2^{t₂} − 1}` (exactly
  uniform with fair coins, `NumberKit.expSampler`, as in `Def_Foundations_Impl_PRGParallel`);
* for `ω < ℓ` it answers the queries of `A` with the lazy table of the nodes of level `ω`
  (`lazyO ℓ ω (ansP ω) (selR i r)`): a query `x = u ‖ b ‖ v` (`|u| = ω`) is answered
  `G*(P(u)_b, v)`, where the pair `P(u)` of a node `u` seen for the `c`-th time (`c` = number of
  nodes already in the table, the book's `ctr`) is uniform in `{0,1}^{2n}` if `c < i`, the
  challenge `r` if `c = i`, and `G(s)` for a fresh uniform seed `s` if `c > i`;
* for `ω ≥ ℓ` it answers with a lazily sampled random function (hybrid `ℓ`);
* it outputs what `A` outputs.

`ReductionLaw p ℓ λ' t₁ t₂ f A B`: on every challenge `r ∈ {0,1}^{2n}`, `B`'s output law is this
law `redLaw`.

## The hybrid argument (`adv_eq`)

With `mix ω i` the game where the first `i` new nodes of level `ω` get uniform pairs and the
others `G(s)` (`selM i`):

* `B` in Experiment 0 (`r = G(s)`) at `(ω, i)` plays `mix ω i` and in Experiment 1 (`r` uniform)
  `mix ω (i + 1)` (`lazy_defer`: drawing the challenge up front is drawing it when the `i`-th node
  appears);
* `mix ω 0` is hybrid `ω` (`lazy_seed_pair`, `lazy_eq_eager`) and `mix ω N` is hybrid `ω + 1` as
  soon as `N ≥ A.time` (`lazy_agree`: `A` makes at most `A.time` queries, so its table never reaches
  position `N`; then `lazy_eq_eager` and `pair_eq_hyb`);
* hybrid `0` is Experiment 0 of Attack Game 4.2 and hybrid `ℓ` Experiment 1
  (`real_eq_hyb0`, `ideal_eq_hybEll`).

Telescoping over `i` and then over `ω`, for `ℓ ≤ 2^{t₁}` and `A.time ≤ 2^{t₂}`:

  `PRFadv[A, F] = 2^{t₁} · 2^{t₂} · PRGadv[B, G]`  (signed),

the book's `ℓ Q · PRGadv[B, G]` with `ℓ` replaced by `2^{t₁} ≤ 2ℓ` and the query bound `Q` by
`2^{t₂} ≤ 2 · A.time` (a machine's queries are bounded by its clock).

## Security in bits (`secure_of_reductionLaw`)

If `G` has `k` bits, and every `A` has a `B` with the reduction law at `t₂ = ⌊log₂ A.time⌋ + 1`
and `cost B ≤ F · (cost A)^e`, then `F` has `λ'` bits as soon as

  `2^{(e + 2) λ' + 2 t₁ + 2} · F ≤ 2^k`.

(An adversary of cost `c ≥ 2^{λ'}` satisfies the bound trivially; for `c < 2^{λ'}`, the factor
`2^{2 t₂} ≤ 4 c²` and `cost B ≤ F c^e` are absorbed by `c^{e+1} < 2^{(e+1) λ'}`.) In bits:
`λ' = (k − 2 t₁ − 2 − log₂ F) / (e + 2)`; the division is the price of a query count that grows
with the adversary.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.GGM

open SigabaNeo Cslib
open scoped ENNReal

/-! ### The reduction law -/

/-- The value laws of `B` at position `i` with challenge `r`: uniform pairs before `i`, `r` at
`i`, `G(s)` for a fresh seed after `i`. -/
noncomputable def selR (n : ℕ) (f : List Bool → List Bool) (i : ℕ) (r : List Bool) :
    ℕ → PMF (List Bool) :=
  fun c => if c < i then uniformWord (n + n) else if c = i then PMF.pure r
    else (uniformWord n).map f

/-- The value laws of `mix ω i`: uniform pairs before `i`, `G(s)` from position `i` on. -/
noncomputable def selM (n : ℕ) (f : List Bool → List Bool) (i : ℕ) : ℕ → PMF (List Bool) :=
  fun c => if c < i then uniformWord (n + n) else (uniformWord n).map f

/-- `B`'s output law at the level `ω` and the position `i`, on the challenge `r`. -/
noncomputable def redOut (n : ℕ) (f : List Bool → List Bool) (ell : ℕ) (A : Machine 1)
    (w0 : List Bool) (ω i : ℕ) (r : List Bool) : PMF (List Bool) :=
  if ω < ell then lazyOut ell ω (ansP n f ω) (selR n f i r) A w0
  else lazyOut ell ell (ansS n f ell) (fun _ => uniformWord n) A w0

/-- **The law of `B`** on the challenge `r`: `ω ← {0, …, 2^{t₁} − 1}`, `i ← {0, …, 2^{t₂} − 1}`,
then `A` against the table challenger `redOut ω i r` on the parameters of the PRF. -/
noncomputable def redLaw (p : PRG.Params) (ell secBits' t1 t2 : ℕ) (f : List Bool → List Bool)
    (A : Machine 1) (r : List Bool) : PMF (List Bool) :=
  (NumberKit.expSampler (2 ^ t1) t1).bind fun ω =>
    (NumberKit.expSampler (2 ^ t2) t2).bind fun i =>
      redOut p.seedLen f ell A (PRF.paramsWord (prfParams p ell secBits')) ω i r

/-- **The reduction law**: on every challenge `r ∈ {0,1}^{2n}` (the word `PRG.challengeWord p r`),
`B`'s output law is `redLaw`. -/
def ReductionLaw (p : PRG.Params) (ell secBits' t1 t2 : ℕ) (f : List Bool → List Bool)
    (A : Machine 1) (B : Machine) : Prop :=
  ∀ r : List Bool, r.length = p.outLen →
    B.run (PRG.challengeWord p r) = redLaw p ell secBits' t1 t2 f A r

/-! ### The steps -/

section Steps

variable (n : ℕ) (f : List Bool → List Bool) (ell : ℕ) (A : Machine 1) (w0 : List Bool)

theorem selR_eq (i : ℕ) (r : List Bool) :
    selR n f i r = selAt (selM n f i) i (PMF.pure r) := by
  funext c
  unfold selR selAt selM
  by_cases h1 : c < i
  · rw [if_pos h1, if_neg (by omega), if_pos h1]
  · by_cases h2 : c = i
    · rw [if_neg h1, if_pos h2, if_pos h2]
    · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]

theorem selAt_real (i : ℕ) : selAt (selM n f i) i ((uniformWord n).map f) = selM n f i := by
  funext c
  unfold selAt selM
  by_cases h2 : c = i
  · subst h2; rw [if_pos rfl, if_neg (lt_irrefl c)]
  · rw [if_neg h2]

theorem selAt_ideal (i : ℕ) : selAt (selM n f i) i (uniformWord (n + n)) = selM n f (i + 1) := by
  funext c
  unfold selAt selM
  by_cases h2 : c = i
  · subst h2; rw [if_pos rfl, if_pos (Nat.lt_succ_self c)]
  · by_cases h1 : c < i
    · rw [if_neg h2, if_pos h1, if_pos (by omega)]
    · rw [if_neg h2, if_neg h1, if_neg (by omega)]

/-- **`B` in Experiment 0** at the level `ω < ℓ` and the position `i` plays `mix ω i`. -/
theorem real_step (ω i : ℕ) :
    (uniformWord n).bind (fun s => lazyOut ell ω (ansP n f ω) (selR n f i (f s)) A w0) =
      lazyOut ell ω (ansP n f ω) (selM n f i) A w0 := by
  have h := lazy_defer ell ω (ansP n f ω) (selM n f i) i ((uniformWord n).map f) A w0
  rw [selAt_real, PMF.bind_map] at h
  rw [← h]
  congr 1
  funext s
  rw [Function.comp_apply, selR_eq]

/-- **`B` in Experiment 1** at the level `ω < ℓ` and the position `i` plays `mix ω (i + 1)`. -/
theorem ideal_step (ω i : ℕ) :
    (uniformWord (n + n)).bind (fun r => lazyOut ell ω (ansP n f ω) (selR n f i r) A w0) =
      lazyOut ell ω (ansP n f ω) (selM n f (i + 1)) A w0 := by
  have h := lazy_defer ell ω (ansP n f ω) (selM n f i) i (uniformWord (n + n)) A w0
  rw [selAt_ideal] at h
  rw [← h]
  congr 1
  funext r
  rw [selR_eq]

/-- **`mix ω 0` is hybrid `ω`.** -/
theorem mix_zero (ω : ℕ) (hω : ω < ell) :
    lazyOut ell ω (ansP n f ω) (selM n f 0) A w0 = hybOut n f ell ω A w0 := by
  have hs : selM n f 0 = fun _ => (uniformWord n).map f := by
    funext c; simp [selM]
  rw [hs, lazy_seed_pair n f ell ω hω, lazy_eq_eager ell ω n _ hω.le]
  rfl

/-- **`mix ω N` is hybrid `ω + 1`** for `N ≥ A.time`. -/
theorem mix_top (ω : ℕ) (hω : ω < ell) (N : ℕ) (hN : A.time ≤ N) :
    lazyOut ell ω (ansP n f ω) (selM n f N) A w0 = hybOut n f ell (ω + 1) A w0 := by
  rw [lazy_agree ell ω (ansP n f ω) (selM n f N) (fun _ => uniformWord (n + n)) N
    (fun c hc => by simp [selM, hc]) A hN w0, lazy_eq_eager ell ω (n + n) _ hω.le,
    pair_eq_hyb n f ell ω hω]

/-- Past the last level, `B` plays hybrid `ℓ`. -/
theorem top_level :
    lazyOut ell ell (ansS n f ell) (fun _ => uniformWord n) A w0 = hybOut n f ell ell A w0 :=
  lazy_eq_eager ell ell n _ le_rfl A w0

end Steps

/-! ### The hybrid argument -/

section Hybrid

variable (p : PRG.Params) (ell secBits' t1 t2 : ℕ) (f : List Bool → List Bool)

/-- `A`'s probability of output `1` in hybrid `j`. -/
noncomputable def hq (A : Machine 1) (j : ℕ) : ℝ≥0∞ :=
  hybOut p.seedLen f ell j A (PRF.paramsWord (prfParams p ell secBits')) [true]

/-- `A`'s probability of output `1` in `mix ω i`. -/
noncomputable def mq (A : Machine 1) (ω i : ℕ) : ℝ≥0∞ :=
  lazyOut ell ω (ansP p.seedLen f ω) (selM p.seedLen f i) A
    (PRF.paramsWord (prfParams p ell secBits')) [true]

/-- `B`'s probability of output `1` at `(ω, i)` in Experiment 0. -/
noncomputable def realQ (A : Machine 1) (ω i : ℕ) : ℝ≥0∞ :=
  if ω < ell then mq p ell secBits' f A ω i else hq p ell secBits' f A ell

/-- `B`'s probability of output `1` at `(ω, i)` in Experiment 1. -/
noncomputable def idealQ (A : Machine 1) (ω i : ℕ) : ℝ≥0∞ :=
  if ω < ell then mq p ell secBits' f A ω (i + 1) else hq p ell secBits' f A ell

/-- A double average over the two index samplers. -/
theorem bind2_apply {β : Type} (G : ℕ → ℕ → PMF β) (b : β) :
    ((NumberKit.expSampler (2 ^ t1) t1).bind fun ω =>
        (NumberKit.expSampler (2 ^ t2) t2).bind fun i => G ω i) b =
      ∑ ω ∈ Finset.range (2 ^ t1), ((2 ^ t1 : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ i ∈ Finset.range (2 ^ t2), ((2 ^ t2 : ℕ) : ℝ≥0∞)⁻¹ * G ω i b := by
  rw [PRGPar.bind_expSampler_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PRGPar.bind_expSampler_apply]

variable (g : Impl PRG.sig)

/-- **`B` in Experiment 0.** -/
theorem accept_real (hn : p.outLen = p.seedLen + p.seedLen) (hf : PRGPar.Computes p g f)
    (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen)
    (A : Machine 1) (B : Machine) (hB : ReductionLaw p ell secBits' t1 t2 f A B) :
    ((PRG.realInstance p g).bind B.run) [true] =
      ∑ ω ∈ Finset.range (2 ^ t1), ((2 ^ t1 : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ i ∈ Finset.range (2 ^ t2), ((2 ^ t2 : ℕ) : ℝ≥0∞)⁻¹ *
          realQ p ell secBits' f A ω i := by
  set w0 := PRF.paramsWord (prfParams p ell secBits')
  have e1 : (PRG.realInstance p g).bind B.run = (uniformWord p.seedLen).bind fun s =>
      redLaw p ell secBits' t1 t2 f A (f s) := by
    rw [PRG.realInstance, PMF.bind_bind]
    apply Probability.PMF.bind_congr_on_support
    intro s hs
    have hl := BitString.length_of_mem_support_uniformList hs
    rw [hf s hl, PMF.pure_map, PMF.pure_bind, hB _ (hfl s hl)]
  rw [e1]
  unfold redLaw
  rw [PMF.bind_comm]
  simp_rw [PMF.bind_comm (uniformWord p.seedLen)]
  rw [bind2_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold realQ redOut mq hq
  by_cases hω : ω < ell
  · simp only [if_pos hω]
    rw [real_step p.seedLen f ell A w0 ω i]
  · simp only [if_neg hω]
    rw [PMF.bind_const, top_level]

/-- **`B` in Experiment 1.** -/
theorem accept_ideal (hn : p.outLen = p.seedLen + p.seedLen)
    (A : Machine 1) (B : Machine) (hB : ReductionLaw p ell secBits' t1 t2 f A B) :
    ((PRG.idealInstance p).bind B.run) [true] =
      ∑ ω ∈ Finset.range (2 ^ t1), ((2 ^ t1 : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ i ∈ Finset.range (2 ^ t2), ((2 ^ t2 : ℕ) : ℝ≥0∞)⁻¹ *
          idealQ p ell secBits' f A ω i := by
  set w0 := PRF.paramsWord (prfParams p ell secBits')
  have e1 : (PRG.idealInstance p).bind B.run = (uniformWord (p.seedLen + p.seedLen)).bind fun r =>
      redLaw p ell secBits' t1 t2 f A r := by
    rw [PRG.idealInstance, PMF.bind_map, ← hn]
    apply Probability.PMF.bind_congr_on_support
    intro r hr
    exact hB r (BitString.length_of_mem_support_uniformList hr)
  rw [e1]
  unfold redLaw
  rw [PMF.bind_comm]
  simp_rw [PMF.bind_comm (uniformWord (p.seedLen + p.seedLen))]
  rw [bind2_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold idealQ redOut mq hq
  by_cases hω : ω < ell
  · simp only [if_pos hω]
    rw [ideal_step p.seedLen f ell A w0 ω i]
  · simp only [if_neg hω]
    rw [PMF.bind_const, top_level]

/-- The probability of output `1` in Attack Game 4.2. -/
theorem outputsOne_eq {σ : Type} (r : PMF (List Bool × σ)) :
    outputsOne r = ((r.map Prod.fst) [true]).toReal := by
  unfold outputsOne prob
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 2

theorem avg2_toReal (x : ℕ → ℕ → ℝ≥0∞) (hx : ∀ ω i, x ω i ≠ ⊤) :
    (∑ ω ∈ Finset.range (2 ^ t1), ((2 ^ t1 : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ i ∈ Finset.range (2 ^ t2), ((2 ^ t2 : ℕ) : ℝ≥0∞)⁻¹ * x ω i).toReal =
      ∑ ω ∈ Finset.range (2 ^ t1), (∑ i ∈ Finset.range (2 ^ t2), (x ω i).toReal / (2 ^ t2 : ℕ)) /
        (2 ^ t1 : ℕ) := by
  have hpos : ∀ t : ℕ, 0 < 2 ^ t := fun t => Nat.two_pow_pos t
  rw [PRGPar.toReal_avg _ (hpos t1) _ (fun ω => by
    refine ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top ?_ (hx ω i)
    simp)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PRGPar.toReal_avg _ (hpos t2) _ (fun i => hx ω i)]

/-- **The hybrid argument (Theorem 4.10)**: for `ℓ ≤ 2^{t₁}` and `A.time ≤ 2^{t₂}`,
`PRFadv[A, F] = 2^{t₁} · 2^{t₂} · PRGadv[B, G]`, signed. -/
theorem adv_eq (hn : p.outLen = p.seedLen + p.seedLen) (hell : ell ≤ 2 ^ t1)
    (hf : PRGPar.Computes p g f)
    (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen)
    (impl : Impl PRF.sig) (himpl : IsGGM p ell secBits' f impl) (A : Machine 1) (B : Machine)
    (hT : A.time ≤ 2 ^ t2) (hB : ReductionLaw p ell secBits' t1 t2 f A B) :
    outputsOne (PRF.prfExp (prfParams p ell secBits') (PRF.realFun (prfParams p ell secBits') impl) A) -
        outputsOne (PRF.prfExp (prfParams p ell secBits') (PRF.idealFun (prfParams p ell secBits')) A) =
      2 ^ t1 * 2 ^ t2 *
        (B.acceptProb (PRG.realInstance p g) - B.acceptProb (PRG.idealInstance p)) := by
  set w0 := PRF.paramsWord (prfParams p ell secBits')
  have hA0 : outputsOne (PRF.prfExp (prfParams p ell secBits')
      (PRF.realFun (prfParams p ell secBits') impl) A) = (hq p ell secBits' f A 0).toReal := by
    rw [outputsOne_eq, real_eq_hyb0 p ell secBits' f impl himpl A]; rfl
  have hAl : outputsOne (PRF.prfExp (prfParams p ell secBits')
      (PRF.idealFun (prfParams p ell secBits')) A) = (hq p ell secBits' f A ell).toReal := by
    rw [outputsOne_eq, ideal_eq_hybEll p ell secBits' f A]; rfl
  have hB0 : B.acceptProb (PRG.realInstance p g) =
      ∑ ω ∈ Finset.range (2 ^ t1), (∑ i ∈ Finset.range (2 ^ t2),
        (realQ p ell secBits' f A ω i).toReal / (2 ^ t2 : ℕ)) / (2 ^ t1 : ℕ) := by
    rw [Machine.acceptProb, accept_real p ell secBits' t1 t2 f g hn hf hfl A B hB,
      avg2_toReal t1 t2 _ (fun ω i => by unfold realQ mq hq; split_ifs <;> exact PMF.apply_ne_top _ _)]
  have hB1 : B.acceptProb (PRG.idealInstance p) =
      ∑ ω ∈ Finset.range (2 ^ t1), (∑ i ∈ Finset.range (2 ^ t2),
        (idealQ p ell secBits' f A ω i).toReal / (2 ^ t2 : ℕ)) / (2 ^ t1 : ℕ) := by
    rw [Machine.acceptProb, accept_ideal p ell secBits' t1 t2 f hn A B hB,
      avg2_toReal t1 t2 _ (fun ω i => by unfold idealQ mq hq; split_ifs <;> exact PMF.apply_ne_top _ _)]
  -- the inner telescoping
  have hin : ∀ ω ∈ Finset.range (2 ^ t1),
      (∑ i ∈ Finset.range (2 ^ t2), (realQ p ell secBits' f A ω i).toReal / (2 ^ t2 : ℕ)) /
          (2 ^ t1 : ℕ) -
        (∑ i ∈ Finset.range (2 ^ t2), (idealQ p ell secBits' f A ω i).toReal / (2 ^ t2 : ℕ)) /
          (2 ^ t1 : ℕ) =
      (if ω < ell then (hq p ell secBits' f A ω).toReal - (hq p ell secBits' f A (ω + 1)).toReal
        else 0) / (2 ^ t2 : ℕ) / (2 ^ t1 : ℕ) := by
    intro ω _
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp only [← sub_div]
    rw [← Finset.sum_div]
    congr 2
    unfold realQ idealQ
    by_cases hω : ω < ell
    · simp only [if_pos hω]
      rw [Finset.sum_range_sub' (fun i => (mq p ell secBits' f A ω i).toReal)]
      unfold mq hq
      rw [mix_zero p.seedLen f ell A w0 ω hω, mix_top p.seedLen f ell A w0 ω hω _ hT]
    · simp only [if_neg hω, sub_self, Finset.sum_const_zero]
  rw [hA0, hAl, hB0, hB1, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hin]
  simp only [div_div]
  rw [← Finset.sum_div]
  have hsplit : ∑ ω ∈ Finset.range (2 ^ t1),
      (if ω < ell then (hq p ell secBits' f A ω).toReal - (hq p ell secBits' f A (ω + 1)).toReal
        else 0) =
      ∑ ω ∈ Finset.range ell,
        ((hq p ell secBits' f A ω).toReal - (hq p ell secBits' f A (ω + 1)).toReal) := by
    rw [← Finset.sum_range_add_sum_Ico _ hell]
    rw [Finset.sum_congr rfl (fun ω hω => if_pos (Finset.mem_range.mp hω)),
      Finset.sum_congr rfl (fun ω hω => if_neg (by
        have := (Finset.mem_Ico.mp hω).1; omega)), Finset.sum_const_zero, add_zero]
  rw [hsplit, Finset.sum_range_sub' (fun ω => (hq p ell secBits' f A ω).toReal)]
  have h1 : ((2 ^ t2 : ℕ) : ℝ) = 2 ^ t2 := by push_cast; ring
  have h2 : ((2 ^ t1 : ℕ) : ℝ) = 2 ^ t1 := by push_cast; ring
  rw [h1, h2]
  field_simp

end Hybrid

/-! ### Security in bits -/

/-- **The arithmetic of the bound.** With `c = cost A ≥ 1`, `aA = 2^{t₁} 2^{t₂} aB`,
`2^{t₂} ≤ 2c`, `aA² ≤ 1`, `2^k aB² ≤ F c^e` and `2^{(e+2) λ' + 2 t₁ + 2} F ≤ 2^k`:
`2^{λ'} aA² ≤ c`. -/
theorem bits_core {secBits' k e t1 t2 F c : ℕ} {aA aB : ℝ} (hc : 1 ≤ c) (ht2 : 2 ^ t2 ≤ 2 * c)
    (hadv : aA = 2 ^ t1 * 2 ^ t2 * aB) (haA : aA ^ 2 ≤ 1)
    (hB : (2 : ℝ) ^ k * aB ^ 2 ≤ F * c ^ e)
    (hpar : 2 ^ ((e + 2) * secBits' + 2 * t1 + 2) * F ≤ 2 ^ k) :
    (2 : ℝ) ^ secBits' * aA ^ 2 ≤ c := by
  set X : ℝ := 2 ^ secBits'
  set C : ℝ := (c : ℝ)
  have hX : 0 < X := by positivity
  have hC1 : (1 : ℝ) ≤ C := by simp only [C]; exact_mod_cast hc
  by_cases hbig : X ≤ C
  · calc X * aA ^ 2 ≤ X * 1 := by gcongr
      _ ≤ C := by linarith
  · push_neg at hbig
    have hK : (0 : ℝ) < 2 ^ k := by positivity
    have hZ : ((2 : ℝ) ^ t2) ^ 2 ≤ 4 * C ^ 2 := by
      have : (2 : ℝ) ^ t2 ≤ 2 * C := by simp only [C]; exact_mod_cast ht2
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) t2]
    have hpar' : X * ((2 : ℝ) ^ t1) ^ 2 * 4 * X ^ (e + 1) * F ≤ 2 ^ k := by
      have : (2 : ℝ) ^ ((e + 2) * secBits' + 2 * t1 + 2) * F ≤ 2 ^ k := by exact_mod_cast hpar
      calc X * ((2 : ℝ) ^ t1) ^ 2 * 4 * X ^ (e + 1) * F =
          (2 : ℝ) ^ ((e + 2) * secBits' + 2 * t1 + 2) * F := by
            simp only [X]
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
              ← pow_add]
            congr 2
            ring
        _ ≤ _ := this
    have hCe : C ^ (e + 1) ≤ X ^ (e + 1) := by
      gcongr
    have hF : (0 : ℝ) ≤ F := by positivity
    have haB : 0 ≤ aB ^ 2 := sq_nonneg _
    have key : (2 : ℝ) ^ k * (X * aA ^ 2) ≤ (2 : ℝ) ^ k * C := by
      calc (2 : ℝ) ^ k * (X * aA ^ 2)
          = X * ((2 : ℝ) ^ t1) ^ 2 * ((2 : ℝ) ^ t2) ^ 2 * ((2 : ℝ) ^ k * aB ^ 2) := by
            rw [hadv]; ring
        _ ≤ X * ((2 : ℝ) ^ t1) ^ 2 * (4 * C ^ 2) * (F * C ^ e) := by
            gcongr
        _ = C * (X * ((2 : ℝ) ^ t1) ^ 2 * 4 * C ^ (e + 1) * F) := by ring
        _ ≤ C * (X * ((2 : ℝ) ^ t1) ^ 2 * 4 * X ^ (e + 1) * F) := by gcongr
        _ ≤ C * (2 : ℝ) ^ k := by gcongr
        _ = (2 : ℝ) ^ k * C := by ring
    exact le_of_mul_le_mul_left key hK

theorem sq_sub_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (a - b) ^ 2 ≤ 1 := by
  nlinarith

theorem outputsOne_mem01 {σ : Type} (r : PMF (List Bool × σ)) :
    0 ≤ outputsOne r ∧ outputsOne r ≤ 1 := by
  rw [outputsOne_eq]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h := (r.map Prod.fst).coe_le_one [true]
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top h)
    ENNReal.one_ne_top).mpr h |>.trans_eq ENNReal.toReal_one

/-- `2^{⌊log₂ T⌋ + 1}` is above `T` and at most `2 · max(T, 1)`. -/
theorem log_bounds (T c : ℕ) (hc : 1 ≤ c) (hT : T ≤ c) :
    T ≤ 2 ^ (Nat.log 2 T + 1) ∧ 2 ^ (Nat.log 2 T + 1) ≤ 2 * c := by
  refine ⟨(Nat.lt_pow_succ_log_self (by norm_num) T).le, ?_⟩
  rw [pow_succ]
  by_cases h0 : T = 0
  · subst h0; simp; omega
  · have := Nat.pow_log_le_self 2 h0
    omega

/-- **Theorem 4.10 given a reduction**: if `G` (computing `f`, `p.outLen = 2n`) has `k` bits,
`F` has the laws of the tree construction, every PRF adversary `A` has a PRG adversary `B` with
the reduction law at `t₂ = ⌊log₂ A.time⌋ + 1` and `cost B ≤ F · (cost A)^e`, and
`2^{(e + 2) λ' + 2 t₁ + 2} · F ≤ 2^k` with `ℓ ≤ 2^{t₁}`, then `F` has `λ'` bits. -/
theorem secure_of_reductionLaw (p : PRG.Params) (ell secBits' t1 e F : ℕ)
    (hn : p.outLen = 2 * p.seedLen) (hell : ell ≤ 2 ^ t1) (g : Impl PRG.sig)
    (f : List Bool → List Bool) (hf : PRGPar.Computes p g f)
    (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen)
    (hsec : PRG.Secure p g) (impl : Impl PRF.sig) (himpl : IsGGM p ell secBits' f impl)
    (hred : ∀ A : Machine 1, ∃ B : Machine,
      ReductionLaw p ell secBits' t1 (Nat.log 2 A.time + 1) f A B ∧ B.cost ≤ F * A.cost ^ e)
    (hpar : 2 ^ ((e + 2) * secBits' + 2 * t1 + 2) * F ≤ 2 ^ p.secBits) :
    PRF.Secure (prfParams p ell secBits') impl := by
  intro A
  obtain ⟨B, hB, hc⟩ := hred A
  have hn' : p.outLen = p.seedLen + p.seedLen := by omega
  have hc1 := A.one_le_cost
  have htc : A.time ≤ A.cost := Nat.le_add_right _ _
  obtain ⟨hT, ht2⟩ := log_bounds A.time A.cost hc1 htc
  have hadv := adv_eq p ell secBits' t1 (Nat.log 2 A.time + 1) f g hn' hell hf hfl impl himpl A B
    hT hB
  unfold IndistBits
  obtain ⟨h0, h1⟩ := outputsOne_mem01 (PRF.prfExp (prfParams p ell secBits')
    (PRF.realFun (prfParams p ell secBits') impl) A)
  obtain ⟨h2, h3⟩ := outputsOne_mem01 (PRF.prfExp (prfParams p ell secBits')
    (PRF.idealFun (prfParams p ell secBits')) A)
  refine bits_core (k := p.secBits) (e := e) (F := F) hc1 ht2 hadv (sq_sub_le_one h0 h1 h2 h3) ?_
    hpar
  have := hsec B
  unfold IndistBits at this
  calc (2 : ℝ) ^ p.secBits * _ ≤ (B.cost : ℝ) := this
    _ ≤ ((F * A.cost ^ e : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (F : ℝ) * (A.cost : ℝ) ^ e := by push_cast; ring

end Foundations.GGM
