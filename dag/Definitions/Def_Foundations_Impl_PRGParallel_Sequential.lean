import Definitions.Def_Foundations_Impl_PRGParallel

/-!
# The sequential (Blum–Micali) composition of a PRG (Boneh–Shoup Theorem 3.3): laws and hybrids

Boneh–Shoup (v0.6), Section 3.4.2 (pp. 59–61): for a PRG `G` over `(S, R × S)` and `n ≥ 1`, the
**`n`-wise sequential composition** `G'` over `(S, Rⁿ × S)` is

  `s₀ ← s; for i ← 1 to n do (rᵢ, sᵢ) ← G(sᵢ₋₁); output (r₁, …, rₙ, sₙ)`.

**Theorem 3.3** (p. 59): if `G` is secure, so is `G'`, with `PRGadv[A, G'] = n · PRGadv[B, G]`.

## Spaces

`S = {0,1}^ℓ`, `R = {0,1}^m`: `G` maps `{0,1}^ℓ` to `{0,1}^L` with `L = m + ℓ` (hypothesis
`hL : p.outLen = m + p.seedLen`), its output read as `(r, s) = (first m bits, last ℓ bits)`. `G'`
maps `{0,1}^ℓ` to `{0,1}^{nm + ℓ}` (`seqParams p m n λ'`), the output `r₁ ‖ … ‖ rₙ ‖ sₙ`
(`seqF m f n`, for `g` computing `f`). The theorem is stated for every `n` (for `n = 0`, `G'` is the
identity, which is trivially secure).

## The hybrid argument (proof of Theorem 3.3, p. 60)

Hybrid `j` (`hybS j`): `r₁, …, r_j ←R R`, `s_j ←R S`, then `n − j` rounds of `G` from `s_j`.
Hybrid `0` is Experiment 0 of `G'` and hybrid `n` is Experiment 1 (`realInstance_seq`,
`idealInstance_seq`). The adversary `B` on its challenge `z = (r, s)` (`L` bits) draws the index
`j`, `nm` fair coins `c` and a seed `s'`, and gives `A` the word `embS j z c s'`:
`c[0 .. jm) ‖ r ‖ (n − j − 1 rounds of G from s)` for `j < n`, the uniform word `c ‖ s'` for `j ≥ n`
(the first `jm` coins are `r₁, …, r_j`). As in `Def_Foundations_Impl_PRGParallel` the index is drawn
**exactly uniformly from `{0, …, 2^t − 1}`** with `t` fair coins (`n ≤ 2^t`; indices `j ≥ n`
contribute nothing), so (`adv_eq`)

  `PRGadv[A, G'] = 2^t · PRGadv[B, G]`,

and (`secure_of_reductionLaw`) `G'` has `λ'` bits when `G` has `k`, `cost B ≤ F · cost A` and
`2^{λ'} · 2^{2t} · F ≤ 2^k`.
-/

set_option linter.unusedSectionVars false

namespace Foundations.PRGSeq

open SigabaNeo Cslib Foundations.PRGPar
open scoped ENNReal

/-! ### Parameters and laws -/

/-- The parameters of the `n`-wise sequential composition with blocks of `m` bits, with `λ'` bits:
seeds of `ℓ` bits, outputs of `nm + ℓ` bits. -/
def seqParams (p : PRG.Params) (m n secBits' : ℕ) : PRG.Params :=
  { secBits := secBits', seedLen := p.seedLen, outLen := n * m + p.seedLen }

/-- `k` rounds of `G` (computing `f`) from the seed `s`: `r₁ ‖ … ‖ r_k ‖ s_k`, each `(rᵢ, sᵢ)` the
first `m` bits and the rest of `f(sᵢ₋₁)`. -/
def seqF (m : ℕ) (f : List Bool → List Bool) : ℕ → List Bool → List Bool
  | 0, s => s
  | k + 1, s => (f s).take m ++ seqF m f k ((f s).drop m)

/-- **The laws of the sequential composition**: on every seed `s ∈ {0,1}^ℓ`, `G'(s) = seqF n s`. -/
def IsSequential (p : PRG.Params) (m n secBits' : ℕ) (f : List Bool → List Bool)
    (g' : Impl PRG.sig) : Prop :=
  ∀ s : List Bool, s.length = p.seedLen →
    PRG.gen (seqParams p m n secBits') g' s = PMF.pure (seqF m f n s)

theorem length_seqF (p : PRG.Params) (m : ℕ) (f : List Bool → List Bool)
    (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) :
    ∀ (k : ℕ) (s : List Bool), s.length = p.seedLen → (seqF m f k s).length = k * m + p.seedLen
  | 0, s, hs => by simp [seqF, hs]
  | k + 1, s, hs => by
    have h := hfl s hs
    rw [seqF, List.length_append, length_seqF p m f hL hfl k _ (by simp [h, hL]), List.length_take,
      h, hL]
    rw [Nat.min_eq_left (by omega)]
    ring

/-! ### Hybrids and the reduction law -/

/-- **Hybrid `j`**: `jm` uniform bits (`r₁, …, r_j`), a uniform seed `s_j`, then `n − j` rounds. -/
noncomputable def hybS (p : PRG.Params) (m n : ℕ) (f : List Bool → List Bool) (j : ℕ) :
    PMF (List Bool) :=
  (uniformWord (j * m)).bind fun u => (uniformWord p.seedLen).map fun s => u ++ seqF m f (n - j) s

/-- `A`'s word in `B`'s simulation with index `j`, challenge `z`, coins `c` (`nm` bits) and seed
`s`. -/
def embS (m n : ℕ) (f : List Bool → List Bool) (j : ℕ) (z c s : List Bool) : List Bool :=
  if j < n then c.take (j * m) ++ (z.take m ++ seqF m f (n - j - 1) (z.drop m)) else c ++ s

/-- **The law of `B`** on the challenge `z`: `j ← {0, …, 2^t − 1}`, `c ←R {0,1}^{nm}`,
`s ←R {0,1}^ℓ`, then `A` on the challenge word of `G'` with `embS j z c s`. -/
noncomputable def redLaw (p : PRG.Params) (m n secBits' t : ℕ) (f : List Bool → List Bool)
    (A : Machine) (z : List Bool) : PMF (List Bool) :=
  (NumberKit.expSampler (2 ^ t) t).bind fun j =>
    (uniformWord (n * m)).bind fun c => (uniformWord p.seedLen).bind fun s =>
      A.run (PRG.challengeWord (seqParams p m n secBits') (embS m n f j z c s))

/-- **The reduction law**: on every challenge `z ∈ {0,1}^L`, `B`'s output law is `redLaw`. -/
def ReductionLaw (p : PRG.Params) (m n secBits' t : ℕ) (f : List Bool → List Bool)
    (A B : Machine) : Prop :=
  ∀ z : List Bool, z.length = p.outLen →
    B.run (PRG.challengeWord p z) = redLaw p m n secBits' t f A z

/-! ### The hybrid steps -/

section Steps

variable (p : PRG.Params) (m n : ℕ) (f : List Bool → List Bool) {β : Type}

theorem hybS_bind (j : ℕ) (K : List Bool → PMF β) :
    (hybS p m n f j).bind K = (uniformWord (j * m)).bind fun u =>
      (uniformWord p.seedLen).bind fun s => K (u ++ seqF m f (n - j) s) := by
  rw [hybS, PMF.bind_bind]
  congr 1
  funext u
  rw [PMF.bind_map]
  rfl

/-- The first `jm` of `nm` fair coins. -/
theorem bind_take (j : ℕ) (hj : j ≤ n) (H : List Bool → PMF β) :
    (uniformWord (n * m)).bind (fun c => H (c.take (j * m))) = (uniformWord (j * m)).bind H := by
  rw [show uniformWord (j * m) = (uniformWord (n * m)).map (List.take (j * m)) from
    (BitString.uniformList_take (Nat.mul_le_mul_right m hj)).symm, PMF.bind_map]
  rfl

/-- **The real step**: `B` with `z = f(s₀)` at index `j < n` plays hybrid `j`. -/
theorem real_step (j : ℕ) (hj : j < n) (K : List Bool → PMF β) :
    (uniformWord p.seedLen).bind (fun s₀ => (uniformWord (n * m)).bind fun c =>
      (uniformWord p.seedLen).bind fun s => K (embS m n f j (f s₀) c s)) =
    (hybS p m n f j).bind K := by
  simp only [embS, if_pos hj, PMF.bind_const]
  have e : ∀ s₀, (f s₀).take m ++ seqF m f (n - j - 1) ((f s₀).drop m) = seqF m f (n - j) s₀ := by
    intro s₀; rw [show n - j = (n - j - 1) + 1 by omega]; rfl
  simp only [e]
  rw [PMF.bind_comm, bind_take m n j hj.le (fun u => (uniformWord p.seedLen).bind fun s₀ =>
    K (u ++ seqF m f (n - j) s₀)), hybS_bind]

/-- **The ideal step**: `B` with a uniform `z` at index `j < n` plays hybrid `j + 1`. -/
theorem ideal_step (hL : p.outLen = m + p.seedLen) (j : ℕ) (hj : j < n) (K : List Bool → PMF β) :
    (uniformWord p.outLen).bind (fun z => (uniformWord (n * m)).bind fun c =>
      (uniformWord p.seedLen).bind fun s => K (embS m n f j z c s)) =
    (hybS p m n f (j + 1)).bind K := by
  simp only [embS, if_pos hj, PMF.bind_const]
  rw [PMF.bind_comm, bind_take m n j hj.le (fun u => (uniformWord p.outLen).bind fun z =>
    K (u ++ (z.take m ++ seqF m f (n - j - 1) (z.drop m)))), hybS_bind, hL]
  rw [show (j + 1) * m = j * m + m by ring, show uniformWord (j * m + m) =
    (uniformWord (j * m)).bind (fun l => (uniformWord m).map (l ++ ·)) from
      BitString.uniformList_add _ _, PMF.bind_bind]
  congr 1
  funext u
  rw [PMF.bind_map]
  refine (BitString.uniformList_bind_split m p.seedLen
    (fun a b => K (u ++ (a ++ seqF m f (n - j - 1) b)))).trans ?_
  congr 1
  funext a
  simp only [Function.comp_apply, List.append_assoc]
  rw [show n - (j + 1) = n - j - 1 by omega]

/-- **Indices past the end**: for `j ≥ n`, `B` plays hybrid `n`, whatever its challenge. -/
theorem past_step {α : Type} (μ : PMF α) (j : ℕ) (hj : n ≤ j) (R : α → List Bool)
    (K : List Bool → PMF β) :
    μ.bind (fun a => (uniformWord (n * m)).bind fun c =>
      (uniformWord p.seedLen).bind fun s => K (embS m n f j (R a) c s)) =
    (hybS p m n f n).bind K := by
  simp only [embS, if_neg (by omega : ¬ j < n), PMF.bind_const]
  rw [hybS_bind, Nat.sub_self]
  rfl

end Steps

/-! ### The two experiments of `G'` are the extreme hybrids -/

section Extremes

variable (p : PRG.Params) (m n secBits' : ℕ) (f : List Bool → List Bool)

/-- Experiment 0 of `G'` is hybrid `0`. -/
theorem realInstance_seq (g' : Impl PRG.sig) (h : IsSequential p m n secBits' f g') :
    PRG.realInstance (seqParams p m n secBits') g' =
      (hybS p m n f 0).map (PRG.challengeWord (seqParams p m n secBits')) := by
  rw [PRG.realInstance, hybS, Nat.zero_mul, show uniformWord 0 = PMF.pure [] from
    BitString.uniformList_zero, PMF.pure_bind, PMF.map_comp,
    ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro s hs
  have hl := BitString.length_of_mem_support_uniformList hs
  rw [h s hl, PMF.pure_map]
  rfl

/-- Experiment 1 of `G'` is hybrid `n`. -/
theorem idealInstance_seq :
    PRG.idealInstance (seqParams p m n secBits') =
      (hybS p m n f n).map (PRG.challengeWord (seqParams p m n secBits')) := by
  rw [PRG.idealInstance, hybS, Nat.sub_self]
  simp only [seqF]
  rw [← BitString.uniformList_add]
  rfl

end Extremes

/-! ### The hybrid argument -/

section Hybrid

variable (p : PRG.Params) (m n secBits' t : ℕ) (f : List Bool → List Bool)

/-- `A`'s probability of output `1` in hybrid `j`. -/
noncomputable def hybQ (A : Machine) (j : ℕ) : ℝ≥0∞ :=
  ((hybS p m n f j).bind fun w => A.run (PRG.challengeWord (seqParams p m n secBits') w)) [true]

variable (g : Impl PRG.sig)

theorem accept_real (hf : Computes p g f)
    (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen)
    (A B : Machine) (hB : ReductionLaw p m n secBits' t f A B) :
    ((PRG.realInstance p g).bind B.run) [true] =
      ∑ i ∈ Finset.range (2 ^ t), ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ * hybQ p m n secBits' f A (min i n) := by
  have e1 : (PRG.realInstance p g).bind B.run = (uniformWord p.seedLen).bind fun s =>
      redLaw p m n secBits' t f A (f s) := by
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
  · rw [min_eq_left hi.le, ← real_step p m n f i hi]
  · rw [min_eq_right (by omega), ← past_step p m n f _ i (by omega) f]

theorem accept_ideal (hL : p.outLen = m + p.seedLen) (A B : Machine)
    (hB : ReductionLaw p m n secBits' t f A B) :
    ((PRG.idealInstance p).bind B.run) [true] =
      ∑ i ∈ Finset.range (2 ^ t), ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ *
        hybQ p m n secBits' f A (min (i + 1) n) := by
  have e1 : (PRG.idealInstance p).bind B.run = (uniformWord p.outLen).bind fun z =>
      redLaw p m n secBits' t f A z := by
    rw [PRG.idealInstance, PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro z hz
    exact hB z (BitString.length_of_mem_support_uniformList hz)
  rw [e1]
  unfold redLaw
  rw [PMF.bind_comm, bind_expSampler_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold hybQ
  by_cases hi : i < n
  · rw [min_eq_left (by omega : i + 1 ≤ n), ← ideal_step p m n f hL i hi]
  · rw [min_eq_right (by omega), ← past_step p m n f _ i (by omega) id]
    rfl

/-- **The hybrid argument (Theorem 3.3)**: for `n ≤ 2^t`,
`PRGadv[A, G'] = 2^t · PRGadv[B, G]`, signed. -/
theorem adv_eq (hn : n ≤ 2 ^ t) (hL : p.outLen = m + p.seedLen) (hf : Computes p g f)
    (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen)
    (g' : Impl PRG.sig) (hg' : IsSequential p m n secBits' f g') (A B : Machine)
    (hB : ReductionLaw p m n secBits' t f A B) :
    A.acceptProb (PRG.realInstance (seqParams p m n secBits') g') -
        A.acceptProb (PRG.idealInstance (seqParams p m n secBits')) =
      2 ^ t * (B.acceptProb (PRG.realInstance p g) - B.acceptProb (PRG.idealInstance p)) := by
  have hA0 : A.acceptProb (PRG.realInstance (seqParams p m n secBits') g') =
      (hybQ p m n secBits' f A 0).toReal := by
    rw [Machine.acceptProb, realInstance_seq p m n secBits' f g' hg', PMF.bind_map]
    rfl
  have hAn : A.acceptProb (PRG.idealInstance (seqParams p m n secBits')) =
      (hybQ p m n secBits' f A n).toReal := by
    rw [Machine.acceptProb, idealInstance_seq p m n secBits' f, PMF.bind_map]
    rfl
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  have hB0 : B.acceptProb (PRG.realInstance p g) =
      ∑ i ∈ Finset.range (2 ^ t), (hybQ p m n secBits' f A (min i n)).toReal /
        ((2 ^ t : ℕ) : ℝ) := by
    rw [Machine.acceptProb, accept_real p m n secBits' t f g hf hfl A B hB,
      toReal_avg _ hpos (fun i => hybQ p m n secBits' f A (min i n)) (fun i => PMF.apply_ne_top _ _)]
  have hB1 : B.acceptProb (PRG.idealInstance p) =
      ∑ i ∈ Finset.range (2 ^ t), (hybQ p m n secBits' f A (min (i + 1) n)).toReal /
        ((2 ^ t : ℕ) : ℝ) := by
    rw [Machine.acceptProb, accept_ideal p m n secBits' t f hL A B hB,
      toReal_avg _ hpos (fun i => hybQ p m n secBits' f A (min (i + 1) n))
        (fun i => PMF.apply_ne_top _ _)]
  rw [hA0, hAn, hB0, hB1, ← Finset.sum_sub_distrib]
  simp only [← sub_div]
  rw [← Finset.sum_div,
    Finset.sum_range_sub' (fun i => (hybQ p m n secBits' f A (min i n)).toReal), min_eq_left
      (Nat.zero_le n), min_eq_right hn]
  have : ((2 ^ t : ℕ) : ℝ) = 2 ^ t := by push_cast; ring
  rw [this]
  field_simp

end Hybrid

/-! ### Security in bits -/

/-- **Theorem 3.3 given a reduction**: if `G` (computing `f`, well formed, `L = m + ℓ`) has `k`
bits, every adversary `A` of `G'` has a reduction `B` with the law `ReductionLaw` and
`cost B ≤ F · cost A`, and `2^{λ'} · 2^{2t} · F ≤ 2^k` with `n ≤ 2^t`, then `G'` has `λ'` bits. -/
theorem secure_of_reductionLaw (p : PRG.Params) (m n secBits' t F : ℕ) (hn : n ≤ 2 ^ t)
    (hL : p.outLen = m + p.seedLen) (g : Impl PRG.sig) (f : List Bool → List Bool)
    (hf : Computes p g f) (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen)
    (hsec : PRG.Secure p g) (g' : Impl PRG.sig) (hg' : IsSequential p m n secBits' f g')
    (hred : ∀ A : Machine, ∃ B : Machine, ReductionLaw p m n secBits' t f A B ∧
      B.cost ≤ F * A.cost)
    (hpar : (2 : ℝ) ^ secBits' * (2 ^ (2 * t) * F) ≤ 2 ^ p.secBits) :
    PRG.Secure (seqParams p m n secBits') g' := by
  intro A
  obtain ⟨B, hB, hc⟩ := hred A
  unfold IndistBits
  refine indistBits_of_reduction (c := 2 ^ t) (k := p.secBits) (F := F) (cB := B.cost)
    (adv_eq p m n secBits' t f g hn hL hf hfl g' hg' A B hB) hc (hsec B) ?_
  rw [← pow_mul, mul_comm t 2]
  exact hpar

/-- **`G'` is well formed** when `G` is (lengths `ℓ ↦ nm + ℓ`). -/
theorem wellFormed_seq (p : PRG.Params) (m n secBits' : ℕ) (f : List Bool → List Bool)
    (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen)
    (g' : Impl PRG.sig) (hg' : IsSequential p m n secBits' f g') :
    PRG.WellFormed (seqParams p m n secBits') g' := by
  intro s hs r hr
  rw [hg' s hs, PMF.support_pure] at hr
  rw [hr]
  exact length_seqF p m f hL hfl n s hs

/-! ### Sanity -/

/-- One round is `G` itself. -/
example (m : ℕ) (f : List Bool → List Bool) (s : List Bool) : seqF m f 1 s = f s := by
  simp [seqF]

end Foundations.PRGSeq
