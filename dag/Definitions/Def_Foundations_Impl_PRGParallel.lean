import Definitions.Def_Foundations_PRG
import Definitions.Def_Foundations_Lamport_Machines

/-!
# The parallel composition of a PRG (Boneh–Shoup Theorem 3.2): laws and hybrid argument

Boneh–Shoup (v0.6), Section 3.4.1 (pp. 54–58): for a PRG `G` over `(S, R)` and a repetition
parameter `n`, the **`n`-wise parallel composition** is the PRG `G'` over `(S^n, R^n)`,

  `G'(s₁, …, sₙ) := (G(s₁), …, G(sₙ))`.

**Theorem 3.2** (p. 55): if `G` is secure, so is `G'`; for every adversary `A` of `G'` there is an
adversary `B` of `G`, an elementary wrapper around `A`, with `PRGadv[A, G'] = n · PRGadv[B, G]`.

## Spaces

`S = {0,1}^ℓ` and `R = {0,1}^L` (`PRG.Params`). `S^n` is `{0,1}^{nℓ}` (the seed of `G'` is cut
into `n` blocks of `ℓ` bits, `Lamport.chunks`) and `R^n` is `{0,1}^{nL}` (the outputs are
concatenated): `parParams p n λ' = (λ', nℓ, nL)`. The uniform law on `{0,1}^{nℓ}` is the law of `n`
independent uniform seeds (`Lamport.uniformList_chunks`).

## Laws

* `Computes p g f`: `g` computes the function `f` on `{0,1}^ℓ` (every implementation computes one,
  `Foundations.PRG.gen_pure`).
* `IsParallel p n λ' f g'`: `G'(s) = f(s₁) ‖ … ‖ f(sₙ)` for every `s ∈ {0,1}^{nℓ}` (`parF`).

## The hybrid argument (proof of Theorem 3.2, p. 57)

Hybrid `j` (`hybW j`, `0 ≤ j ≤ n`): the first `j` blocks uniform in `R`, the others `G(sᵢ)` for
uniform seeds. Hybrid `0` is Experiment 0 of `G'` and hybrid `n` Experiment 1 (`realInstance_par`,
`idealInstance_par`).

The adversary `B` on its challenge `r` draws the hybrid index `j`, uniform seeds `xs` and uniform
blocks `us`, and runs `A` on `us₀ ‖ … ‖ u_{j−1} ‖ r ‖ G(x_{j+1}) ‖ … ‖ G(x_{n−1})` (`embW`).

**Modelling choice: the index sampler.** The book draws `j` uniformly from `{1, …, n}`. A machine
with fair coins and a fixed clock cannot draw an exactly uniform index unless `n` is a power of
two, and the telescoping sum needs exact uniformity (an index law that is only *close* to uniform
breaks the cancellation of the intermediate hybrids). `B` therefore draws `j` uniformly from
`{0, …, 2^t − 1}` with `t` fair coins (`NumberKit.expSampler (2^t) t`, exactly uniform), for any `t`
with `n ≤ 2^t`; for `j ≥ n` the word given to `A` is fully uniform and independent of `r` (the
formula `embW` simply puts no block at position `j`), so these indices contribute nothing to the
advantage. Hence (`adv_eq`)

  `PRGadv[A, G'] = 2^t · PRGadv[B, G]`,

which is the book's equality with `n` replaced by `2^t ≤ 2n` (taking `t = ⌈log₂ n⌉`). The
reduction law `ReductionLaw` states `B`'s output law on every challenge `r ∈ {0,1}^L`.

## Security in bits

`PRG.Secure` is a *squared* advantage: `2^λ · PRGadv² ≤ cost`. If `G` has `k` bits and `B` costs
at most `F · cost A`, then `G'` has `λ'` bits as soon as `2^{λ'} · 2^{2t} · F ≤ 2^k`
(`secure_of_reductionLaw`), i.e. `λ' = k − 2t − log₂ F`: the hybrid over `n` positions loses
`log₂ n` (`t`) bits of advantage and `2 log₂ n` bits in the squared form.

## Main results

* `adv_eq`: the hybrid argument, exact;
* `secure_of_reductionLaw`: Theorem 3.2 given a reduction;
* `wellFormed_par`: `G'` maps `{0,1}^{nℓ}` into `{0,1}^{nL}` when `G` is well formed.
-/

set_option linter.unusedSectionVars false

namespace Foundations.PRGPar

open SigabaNeo Cslib Foundations.Lamport
open scoped ENNReal

/-! ### Parameters and laws -/

/-- The parameters of the `n`-wise parallel composition, with `λ'` bits: seeds of `nℓ` bits,
outputs of `nL` bits. -/
def parParams (p : PRG.Params) (n secBits' : ℕ) : PRG.Params :=
  { secBits := secBits', seedLen := n * p.seedLen, outLen := n * p.outLen }

/-- `g` computes the function `f` on the seeds `{0,1}^ℓ`. -/
def Computes (p : PRG.Params) (g : Impl PRG.sig) (f : List Bool → List Bool) : Prop :=
  ∀ s : List Bool, s.length = p.seedLen → PRG.gen p g s = PMF.pure (f s)

/-- `G'(s) = f(s₁) ‖ … ‖ f(sₙ)`, `sᵢ` the `n` blocks of `ℓ` bits of `s`. -/
def parF (ℓ n : ℕ) (f : List Bool → List Bool) (s : List Bool) : List Bool :=
  ((chunks ℓ n s).map f).flatten

/-- **The laws of the parallel composition**: on every seed `s ∈ {0,1}^{nℓ}`, `G'(s) = parF s`. -/
def IsParallel (p : PRG.Params) (n secBits' : ℕ) (f : List Bool → List Bool)
    (g' : Impl PRG.sig) : Prop :=
  ∀ s : List Bool, s.length = n * p.seedLen →
    PRG.gen (parParams p n secBits') g' s = PMF.pure (parF p.seedLen n f s)

/-! ### Blocks -/

theorem length_chunks (m : ℕ) : ∀ (N : ℕ) (w : List Bool), (chunks m N w).length = N
  | 0, _ => rfl
  | N + 1, w => by simp [chunks, length_chunks m N]

theorem chunks_words (m : ℕ) : ∀ (N : ℕ) (w : List Bool), w.length = N * m →
    ∀ c ∈ chunks m N w, c.length = m
  | 0, _, _ => by simp [chunks]
  | N + 1, w, hw => by
    intro c hc
    simp only [chunks, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp [hw]; nlinarith
    · exact chunks_words m N (w.drop m) (by simp [hw]; rw [Nat.succ_mul]; omega) c hc

theorem flatten_chunks (m : ℕ) : ∀ (N : ℕ) (w : List Bool), w.length = N * m →
    (chunks m N w).flatten = w
  | 0, w, hw => by simp at hw; simp [chunks, hw]
  | N + 1, w, hw => by
    simp only [chunks, List.flatten_cons]
    rw [flatten_chunks m N (w.drop m) (by simp [hw]; rw [Nat.succ_mul]; omega)]
    exact List.take_append_drop m w

theorem length_flatten_eq (m : ℕ) : ∀ (ws : List (List Bool)), (∀ w ∈ ws, w.length = m) →
    ws.flatten.length = ws.length * m
  | [], _ => by simp
  | w :: ws, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h w (by simp), length_flatten_eq m ws (fun x hx => h x (by simp [hx]))]
    ring

theorem length_parF (p : PRG.Params) (n : ℕ) (f : List Bool → List Bool)
    (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen)
    (s : List Bool) (hs : s.length = n * p.seedLen) : (parF p.seedLen n f s).length = n * p.outLen := by
  unfold parF
  rw [length_flatten_eq p.outLen _ (fun w hw => by
    simp only [List.mem_map] at hw
    obtain ⟨c, hc, rfl⟩ := hw
    exact hfl c (chunks_words _ n s hs c hc))]
  simp [length_chunks]

/-! ### Hybrids -/

/-- Hybrid `j` as a list of blocks: the first `j` blocks from `us`, the others from `ys`. -/
def mixW (n j : ℕ) (us ys : List (List Bool)) : List (List Bool) :=
  (List.range n).map fun i => if i < j then us.getD i [] else ys.getD i []

/-- `B`'s list of blocks: the first `j` from `us`, the challenge `r` at position `j`, the others
from `ys`. -/
def embW (n j : ℕ) (r : List Bool) (us ys : List (List Bool)) : List (List Bool) :=
  (List.range n).map fun i => if i < j then us.getD i [] else if i = j then r else ys.getD i []

/-- **Hybrid `j`**: the concatenation of the first `j` blocks uniform in `{0,1}^L` and the
remaining ones `f(xᵢ)` for uniform seeds `xᵢ`. -/
noncomputable def hybW (p : PRG.Params) (n : ℕ) (f : List Bool → List Bool) (j : ℕ) :
    PMF (List Bool) :=
  (uniformWords p.seedLen n).bind fun xs =>
    (uniformWords p.outLen n).map fun us => (mixW n j us (xs.map f)).flatten

theorem embW_eq_set_ys (n j : ℕ) (hj : j < n) (r : List Bool) (us ys : List (List Bool))
    (hys : ys.length = n) : embW n j r us ys = mixW n j us (ys.set j r) := by
  unfold embW mixW
  refine List.map_congr_left fun i hi => ?_
  split_ifs with h1 h2
  · rfl
  · subst h2; rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
  · rw [List.getD_set_ne (Ne.symm h2)]

theorem embW_eq_set_us (n j : ℕ) (hj : j < n) (r : List Bool) (us ys : List (List Bool))
    (hus : us.length = n) : embW n j r us ys = mixW n (j + 1) (us.set j r) ys := by
  unfold embW mixW
  refine List.map_congr_left fun i hi => ?_
  split_ifs with h1 h2 h3 h4 h5
  · rw [List.getD_set_ne (by omega)]
  · omega
  · subst h3; rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
  · omega
  · omega
  · rfl

theorem embW_of_le (n j : ℕ) (hj : n ≤ j) (r : List Bool) (us ys : List (List Bool)) :
    embW n j r us ys = mixW n n us ys := by
  unfold embW mixW
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < n := List.mem_range.mp hi
  rw [if_pos (by omega), if_pos hi']

theorem mixW_zero (n : ℕ) (us ys : List (List Bool)) (hys : ys.length = n) : mixW n 0 us ys = ys := by
  unfold mixW
  simp only [Nat.not_lt_zero, if_false]
  apply List.ext_getElem (by simp [hys])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ h2]

theorem mixW_self (n : ℕ) (us ys : List (List Bool)) (hus : us.length = n) : mixW n n us ys = us := by
  unfold mixW
  apply List.ext_getElem (by simp [hus])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [if_pos (by simpa using h1), List.getD_eq_getElem _ _ h2]

/-! ### The reduction law -/

/-- **The law of `B`** on the challenge `r`: `j ← {0, …, 2^t − 1}` (`t` fair coins), seeds
`xs ←R ({0,1}^ℓ)^n`, blocks `us ←R ({0,1}^L)^n`, then `A` on the challenge word of `G'` with
`embW n j r us (xs.map f)`. -/
noncomputable def redLaw (p : PRG.Params) (n secBits' t : ℕ) (f : List Bool → List Bool)
    (A : Machine) (r : List Bool) : PMF (List Bool) :=
  (NumberKit.expSampler (2 ^ t) t).bind fun j =>
    (uniformWords p.seedLen n).bind fun xs =>
      (uniformWords p.outLen n).bind fun us =>
        A.run (PRG.challengeWord (parParams p n secBits') (embW n j r us (xs.map f)).flatten)

/-- **The reduction law**: on every challenge `r ∈ {0,1}^L`, `B`'s output law is `redLaw`. -/
def ReductionLaw (p : PRG.Params) (n secBits' t : ℕ) (f : List Bool → List Bool) (A B : Machine) :
    Prop :=
  ∀ r : List Bool, r.length = p.outLen →
    B.run (PRG.challengeWord p r) = redLaw p n secBits' t f A r

/-! ### The hybrid steps -/

section Steps

variable (p : PRG.Params) (n : ℕ) (f : List Bool → List Bool) {β : Type}

/-- **The real step**: `B` with `r = f(s)` at index `j < n` plays hybrid `j`. -/
theorem real_step (j : ℕ) (hj : j < n) (K : List Bool → PMF β) :
    (uniformWord p.seedLen).bind (fun s => (uniformWords p.seedLen n).bind fun xs =>
      (uniformWords p.outLen n).bind fun us => K (embW n j (f s) us (xs.map f)).flatten) =
    (hybW p n f j).bind K := by
  rw [PMF.bind_comm, hybW, PMF.bind_bind]
  have h1 : ∀ xs ∈ (uniformWords p.seedLen n).support,
      ((uniformWord p.seedLen).bind fun s => (uniformWords p.outLen n).bind fun us =>
        K (embW n j (f s) us (xs.map f)).flatten) =
      ((uniformWord p.seedLen).map fun s => xs.set j s).bind fun xs' =>
        (uniformWords p.outLen n).bind fun us => K (mixW n j us (xs'.map f)).flatten := by
    intro xs hxs
    have hl := (mem_support_uniformWords hxs).1
    rw [PMF.bind_map]
    congr 1
    funext s
    simp only [Function.comp_apply, List.map_set]
    congr 1
    funext us
    rw [embW_eq_set_ys n j hj _ us _ (by simp [hl])]
  rw [Probability.PMF.bind_congr_on_support _ _ _ h1, ← PMF.bind_bind,
    uniformWords_resample p.seedLen n j hj]
  congr 1
  funext xs
  rw [PMF.bind_map]
  rfl

/-- **The ideal step**: `B` with a uniform `r` at index `j < n` plays hybrid `j + 1`. -/
theorem ideal_step (j : ℕ) (hj : j < n) (K : List Bool → PMF β) :
    (uniformWord p.outLen).bind (fun r => (uniformWords p.seedLen n).bind fun xs =>
      (uniformWords p.outLen n).bind fun us => K (embW n j r us (xs.map f)).flatten) =
    (hybW p n f (j + 1)).bind K := by
  rw [PMF.bind_comm, hybW, PMF.bind_bind]
  congr 1
  funext xs
  rw [PMF.bind_comm, PMF.bind_map]
  have h1 : ∀ us ∈ (uniformWords p.outLen n).support,
      ((uniformWord p.outLen).bind fun r => K (embW n j r us (xs.map f)).flatten) =
      ((uniformWord p.outLen).map fun r => us.set j r).bind fun us' =>
        K (mixW n (j + 1) us' (xs.map f)).flatten := by
    intro us hus
    have hl := (mem_support_uniformWords hus).1
    rw [PMF.bind_map]
    congr 1
    funext r
    simp only [Function.comp_apply]
    rw [embW_eq_set_us n j hj _ us _ hl]
  rw [Probability.PMF.bind_congr_on_support _ _ _ h1, ← PMF.bind_bind,
    uniformWords_resample p.outLen n j hj]
  rfl

/-- **Indices past the end**: for `j ≥ n`, `B` plays hybrid `n`, whatever its challenge. -/
theorem past_step {α : Type} (μ : PMF α) (j : ℕ) (hj : n ≤ j) (R : α → List Bool)
    (K : List Bool → PMF β) :
    μ.bind (fun a => (uniformWords p.seedLen n).bind fun xs =>
      (uniformWords p.outLen n).bind fun us => K (embW n j (R a) us (xs.map f)).flatten) =
    (hybW p n f n).bind K := by
  simp only [embW_of_le n j hj]
  rw [PMF.bind_const, hybW, PMF.bind_bind]
  congr 1
  funext xs
  rw [PMF.bind_map]
  rfl

end Steps

/-! ### The two experiments of `G'` are the extreme hybrids -/

section Extremes

variable (p : PRG.Params) (n secBits' : ℕ) (f : List Bool → List Bool)

theorem hybW_zero : hybW p n f 0 = (uniformWords p.seedLen n).map fun xs => (xs.map f).flatten := by
  rw [hybW, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro xs hxs
  have hl := (mem_support_uniformWords hxs).1
  simp only [Function.comp_apply]
  rw [show (fun us => (mixW n 0 us (xs.map f)).flatten) = fun _ => (xs.map f).flatten from
    funext fun us => by rw [mixW_zero n us _ (by simp [hl])]]
  exact PMF.map_const _ _

theorem hybW_n : hybW p n f n = (uniformWords p.outLen n).map List.flatten := by
  rw [hybW]
  rw [show ((uniformWords p.seedLen n).bind fun xs =>
      (uniformWords p.outLen n).map fun us => (mixW n n us (xs.map f)).flatten) =
      (uniformWords p.seedLen n).bind fun _ => (uniformWords p.outLen n).map List.flatten from
    Probability.PMF.bind_congr_on_support _ _ _ fun xs _ => Glue.map_congr_supp _ fun us hus => by
      rw [mixW_self n us _ (mem_support_uniformWords hus).1]]
  exact PMF.bind_const _ _

/-- Experiment 0 of `G'` is hybrid `0`. -/
theorem realInstance_par (g' : Impl PRG.sig) (h : IsParallel p n secBits' f g') :
    PRG.realInstance (parParams p n secBits') g' =
      (hybW p n f 0).map (PRG.challengeWord (parParams p n secBits')) := by
  rw [PRG.realInstance, hybW_zero, PMF.map_comp]
  have e : ((uniformWord (parParams p n secBits').seedLen).bind fun s =>
      (PRG.gen (parParams p n secBits') g' s).map (PRG.challengeWord (parParams p n secBits'))) =
      (uniformWord (n * p.seedLen)).map
        ((PRG.challengeWord (parParams p n secBits') ∘ fun xs => (xs.map f).flatten) ∘
          chunks p.seedLen n) := by
    rw [← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro s hs
    have hl := BitString.length_of_mem_support_uniformList hs
    rw [h s hl, PMF.pure_map]
    rfl
  rw [e, ← PMF.map_comp, uniformList_chunks]

/-- Experiment 1 of `G'` is hybrid `n`. -/
theorem idealInstance_par :
    PRG.idealInstance (parParams p n secBits') =
      (hybW p n f n).map (PRG.challengeWord (parParams p n secBits')) := by
  rw [PRG.idealInstance, hybW_n, PMF.map_comp, ← uniformList_chunks p.outLen n, PMF.map_comp]
  refine Glue.map_congr_supp _ fun w hw => ?_
  simp only [Function.comp_apply]
  rw [flatten_chunks p.outLen n w (BitString.length_of_mem_support_uniformList hw)]

end Extremes

/-! ### The hybrid argument -/

section Hybrid

variable (p : PRG.Params) (n secBits' t : ℕ) (f : List Bool → List Bool)

/-- `A`'s probability of output `1` in hybrid `j`, as an extended real. -/
noncomputable def hybQ (A : Machine) (j : ℕ) : ℝ≥0∞ :=
  ((hybW p n f j).bind fun w => A.run (PRG.challengeWord (parParams p n secBits') w)) [true]

/-- A bind over the exact index sampler is an average over `2^t` indices. -/
theorem bind_expSampler_apply {β : Type} (G : ℕ → PMF β) (b : β) :
    ((NumberKit.expSampler (2 ^ t) t).bind G) b =
      ∑ i ∈ Finset.range (2 ^ t), ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ * G i b := by
  rw [NumberKit.expSampler, PMF.bind_map, PMF.bind_apply, tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, Function.comp_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ * G (i % 2 ^ t) b)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]

theorem hybQ_ne_top (A : Machine) (j : ℕ) : hybQ p n secBits' f A j ≠ ⊤ := PMF.apply_ne_top _ _

variable (g : Impl PRG.sig)

/-- **`B` in Experiment 0**: the average of hybrid `min j n` over the index. -/
theorem accept_real (hf : Computes p g f)
    (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen)
    (A B : Machine) (hB : ReductionLaw p n secBits' t f A B) :
    ((PRG.realInstance p g).bind B.run) [true] =
      ∑ i ∈ Finset.range (2 ^ t), ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ * hybQ p n secBits' f A (min i n) := by
  have e1 : (PRG.realInstance p g).bind B.run = (uniformWord p.seedLen).bind fun s =>
      redLaw p n secBits' t f A (f s) := by
    rw [PRG.realInstance, PMF.bind_bind]
    apply Probability.PMF.bind_congr_on_support
    intro s hs
    have hl := BitString.length_of_mem_support_uniformList hs
    rw [hf s hl, PMF.pure_map, PMF.pure_bind, hB _ (hfl s hl)]
  rw [e1]
  unfold redLaw
  rw [PMF.bind_comm, bind_expSampler_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold hybQ
  by_cases hi : i < n
  · rw [min_eq_left hi.le, ← real_step p n f i hi]
  · rw [min_eq_right (by omega), ← past_step p n f _ i (by omega) f]

/-- **`B` in Experiment 1**: the average of hybrid `min (j + 1) n` over the index. -/
theorem accept_ideal (A B : Machine) (hB : ReductionLaw p n secBits' t f A B) :
    ((PRG.idealInstance p).bind B.run) [true] =
      ∑ i ∈ Finset.range (2 ^ t), ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ * hybQ p n secBits' f A (min (i + 1) n) := by
  have e1 : (PRG.idealInstance p).bind B.run = (uniformWord p.outLen).bind fun r =>
      redLaw p n secBits' t f A r := by
    rw [PRG.idealInstance, PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro r hr
    exact hB r (BitString.length_of_mem_support_uniformList hr)
  rw [e1]
  unfold redLaw
  rw [PMF.bind_comm, bind_expSampler_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold hybQ
  by_cases hi : i < n
  · rw [min_eq_left (by omega : i + 1 ≤ n), ← ideal_step p n f i hi]
  · rw [min_eq_right (by omega), ← past_step p n f _ i (by omega) id]
    rfl

theorem toReal_avg (N : ℕ) (hN : 0 < N) (a : ℕ → ℝ≥0∞) (ha : ∀ i, a i ≠ ⊤) :
    (∑ i ∈ Finset.range N, ((N : ℕ) : ℝ≥0∞)⁻¹ * a i).toReal =
      ∑ i ∈ Finset.range N, (a i).toReal / N := by
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (by simp; omega) (ha i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  ring

/-- **The hybrid argument (Theorem 3.2)**: for `n ≤ 2^t`,
`PRGadv[A, G'] = 2^t · PRGadv[B, G]`, signed. -/
theorem adv_eq (hn : n ≤ 2 ^ t) (hf : Computes p g f)
    (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen)
    (g' : Impl PRG.sig) (hg' : IsParallel p n secBits' f g') (A B : Machine)
    (hB : ReductionLaw p n secBits' t f A B) :
    A.acceptProb (PRG.realInstance (parParams p n secBits') g') -
        A.acceptProb (PRG.idealInstance (parParams p n secBits')) =
      2 ^ t * (B.acceptProb (PRG.realInstance p g) - B.acceptProb (PRG.idealInstance p)) := by
  have hA0 : A.acceptProb (PRG.realInstance (parParams p n secBits') g') =
      (hybQ p n secBits' f A 0).toReal := by
    rw [Machine.acceptProb, realInstance_par p n secBits' f g' hg', PMF.bind_map]
    rfl
  have hAn : A.acceptProb (PRG.idealInstance (parParams p n secBits')) =
      (hybQ p n secBits' f A n).toReal := by
    rw [Machine.acceptProb, idealInstance_par p n secBits' f, PMF.bind_map]
    rfl
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  have hB0 : B.acceptProb (PRG.realInstance p g) =
      ∑ i ∈ Finset.range (2 ^ t), (hybQ p n secBits' f A (min i n)).toReal / ((2 ^ t : ℕ) : ℝ) := by
    rw [Machine.acceptProb, accept_real p n secBits' t f g hf hfl A B hB,
      toReal_avg _ hpos _ (fun i => hybQ_ne_top p n secBits' f A _)]
  have hB1 : B.acceptProb (PRG.idealInstance p) =
      ∑ i ∈ Finset.range (2 ^ t), (hybQ p n secBits' f A (min (i + 1) n)).toReal /
        ((2 ^ t : ℕ) : ℝ) := by
    rw [Machine.acceptProb, accept_ideal p n secBits' t f A B hB,
      toReal_avg _ hpos _ (fun i => hybQ_ne_top p n secBits' f A _)]
  rw [hA0, hAn, hB0, hB1, ← Finset.sum_sub_distrib]
  simp only [← sub_div]
  rw [← Finset.sum_div,
    Finset.sum_range_sub' (fun i => (hybQ p n secBits' f A (min i n)).toReal), min_eq_left
      (le_refl 0 |>.trans (Nat.zero_le n)), min_eq_right hn]
  have : ((2 ^ t : ℕ) : ℝ) = 2 ^ t := by push_cast; ring
  rw [this]
  field_simp

end Hybrid

/-! ### Security in bits -/

/-- **The arithmetic of a distinguishing reduction**: if `adv_A = c · adv_B`, `cost B ≤ F · cost A`
and `B` has `k` bits, then `A` has `λ` bits as soon as `2^λ · c² · F ≤ 2^k`. -/
theorem indistBits_of_reduction {secBits k F cA cB : ℕ} {c advA advB : ℝ}
    (hadv : advA = c * advB) (hcost : cB ≤ F * cA) (hhard : (2 : ℝ) ^ k * advB ^ 2 ≤ cB)
    (hpar : (2 : ℝ) ^ secBits * (c ^ 2 * F) ≤ 2 ^ k) : (2 : ℝ) ^ secBits * advA ^ 2 ≤ cA := by
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hcost' : (cB : ℝ) ≤ F * cA := by exact_mod_cast hcost
  have hcA : (0 : ℝ) ≤ cA := by positivity
  have h1 : (2 : ℝ) ^ k * ((2 : ℝ) ^ secBits * advA ^ 2) =
      (2 : ℝ) ^ secBits * c ^ 2 * ((2 : ℝ) ^ k * advB ^ 2) := by rw [hadv]; ring
  have h2 : (2 : ℝ) ^ secBits * c ^ 2 * ((2 : ℝ) ^ k * advB ^ 2) ≤
      (2 : ℝ) ^ secBits * c ^ 2 * (F * cA) :=
    mul_le_mul_of_nonneg_left (hhard.trans hcost') (by positivity)
  have h3 : (2 : ℝ) ^ secBits * c ^ 2 * (F * cA) ≤ 2 ^ k * cA := by
    have := mul_le_mul_of_nonneg_right hpar hcA
    nlinarith
  exact le_of_mul_le_mul_left (h1 ▸ h2.trans h3) hk

/-- **Theorem 3.2 given a reduction**: if `G` (computing `f`, well formed) has `k` bits, every
adversary `A` of `G'` has a reduction `B` with the law `ReductionLaw` and `cost B ≤ F · cost A`,
and `2^{λ'} · 2^{2t} · F ≤ 2^k` with `n ≤ 2^t`, then `G'` has `λ'` bits. -/
theorem secure_of_reductionLaw (p : PRG.Params) (n secBits' t F : ℕ) (hn : n ≤ 2 ^ t)
    (g : Impl PRG.sig) (f : List Bool → List Bool) (hf : Computes p g f)
    (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen)
    (hsec : PRG.Secure p g) (g' : Impl PRG.sig) (hg' : IsParallel p n secBits' f g')
    (hred : ∀ A : Machine, ∃ B : Machine, ReductionLaw p n secBits' t f A B ∧ B.cost ≤ F * A.cost)
    (hpar : (2 : ℝ) ^ secBits' * (2 ^ (2 * t) * F) ≤ 2 ^ p.secBits) :
    PRG.Secure (parParams p n secBits') g' := by
  intro A
  obtain ⟨B, hB, hc⟩ := hred A
  unfold IndistBits
  refine indistBits_of_reduction (c := 2 ^ t) (k := p.secBits) (F := F) (cB := B.cost)
    (adv_eq p n secBits' t f g hn hf hfl g' hg' A B hB) hc (hsec B) ?_
  rw [← pow_mul, mul_comm t 2]
  exact hpar

/-- **`G'` is well formed** when `G` is (lengths `nℓ ↦ nL`). -/
theorem wellFormed_par (p : PRG.Params) (n secBits' : ℕ) (f : List Bool → List Bool)
    (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen)
    (g' : Impl PRG.sig) (hg' : IsParallel p n secBits' f g') :
    PRG.WellFormed (parParams p n secBits') g' := by
  intro s hs r hr
  rw [hg' s hs, PMF.support_pure] at hr
  rw [hr]
  exact length_parF p n f hfl s hs

/-- A well-formed `g` computing `f` maps seeds to outputs of `L` bits. -/
theorem length_of_wellFormed {p : PRG.Params} {g : Impl PRG.sig} {f : List Bool → List Bool}
    (hf : Computes p g f) (hw : PRG.WellFormed p g) :
    ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen := by
  intro s hs
  exact hw s hs (f s) (by rw [hf s hs]; simp)

/-! ### Sanity -/

/-- Two blocks: `G'(s₁ ‖ s₂) = f(s₁) ‖ f(s₂)`. -/
example (f : List Bool → List Bool) (s₁ s₂ : List Bool) (h : s₁.length = 3) :
    parF 3 2 f (s₁ ++ s₂) = f s₁ ++ f (s₂.take 3) := by
  simp [parF, chunks, List.take_left' h, List.drop_left' h]

end Foundations.PRGPar
