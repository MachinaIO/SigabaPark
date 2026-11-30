import Definitions.Def_Foundations_Impl_ElGamal

/-!
# Oracle-game kit for chosen-ciphertext proofs (used by the Cramer–Shoup scheme `E_CS`)

Generic lemmas about stateful oracles run by oracle programs (`ProbOracleComp.runWith`), for
the game-hopping proof of Boneh–Shoup (v0.6) Theorem 12.9 (Section 12.5.3, p. 489–493) and other
CCA proofs with adaptive decryption queries:

* `runWith_congr_inv`: two oracles that agree on the states of an invariant, which they keep, run
  every program alike.
* `runWith_factor_rel`: **relational one-shot factoring.** An oracle `O` whose single "drawing"
  query draws `r ← ν` and from then on behaves as `O' r` (on the states related to `r`), while
  before the draw every query answers as `O' r` for every `r` in the support of `ν`: running a
  program against `O` is drawing `r ← ν` first and running it against `O' r`. This moves the
  challenger's encryption randomness (`β`, and everything computed from it) to the initialization
  step, as in Fig. 12.3.
* `runWith_flag_mono`, `runWith_until_bad`, `until_bad_close`: **the Difference Lemma for
  oracle games** (Theorem 4.7 of the book) with an explicit flag in the oracle state: two oracles
  on states `σ × Bool` that answer identically as long as the flag stays down, and keep the flag
  up once it is set, give the same law to the outcomes with the flag down; hence every event has
  probabilities within the probability that the flag is raised (which is the same in both games).
* `runWith_forget`: running against an oracle that only adds a flag to the state of another one
  gives the same output law.
* `close_of_ge`: if `μ ≥ (1 − ε) · ν` pointwise, every event after a common kernel has
  probabilities within `ε` (used for "uniform on `Z_q`" versus "uniform on `Z_q \ {αβ}`", with
  `ε = 1/q`, Exercise 10.7 of the book).
* `abs_outer_bind_sub_le`: averaging a pointwise bound over a common first draw.
-/

namespace Foundations

open SigabaNeo Cslib
open scoped ENNReal

namespace CSKit

variable {Q σ α : Type}

/-- Two oracles that agree on the states of an invariant, which they keep, run every program
alike from such a state. -/
theorem runWith_congr_inv (O O' : Q → StateT σ PMF (List Bool)) (Inv : σ → Prop)
    (h : ∀ s, Inv s → ∀ q, O q s = O' q s ∧ ∀ y ∈ (O q s).support, Inv y.2)
    (P : ProbOracleComp (fun _ : Q => List Bool) α) :
    ∀ s, Inv s → ProbOracleComp.runWith O P s = ProbOracleComp.runWith O' P s := by
  induction P using ProbOracleComp.induction with
  | pure a => intro s _; simp
  | sample_bind n cont ih =>
    intro s hs
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
    exact congrArg _ (funext fun i => ih i s hs)
  | query_bind q cont ih =>
    intro s hs
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_query]
    obtain ⟨e, hinv⟩ := h s hs q
    rw [← e]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    exact ih y.1 y.2 (hinv y hy)

/-- **Relational one-shot factoring.** Before the draw (states with `Pre`), every query is either
answered by `O` as by `O' r` for every `r` in the support of `ν` (keeping `Pre`), or is the drawing
query: `O` answers as `O' r` for `r ← ν`, and `O' r` moves to states related to `r`. On states
related to `r`, `O` and `O' r` agree and keep the relation. Then running a program against `O` is
drawing `r ← ν` first and running it against `O' r`. -/
theorem runWith_factor_rel {R : Type} (ν : PMF R)
    (O : Q → StateT σ PMF (List Bool)) (O' : R → Q → StateT σ PMF (List Bool))
    (Pre : σ → Prop) (Rel : R → σ → Prop)
    (hpost : ∀ r ∈ ν.support, ∀ s, Rel r s → ∀ q,
      O q s = O' r q s ∧ ∀ y ∈ (O q s).support, Rel r y.2)
    (hpre : ∀ s, Pre s → ∀ q,
      ((∀ r ∈ ν.support, O' r q s = O q s) ∧ ∀ y ∈ (O q s).support, Pre y.2) ∨
      (O q s = ν.bind (fun r => O' r q s) ∧
        ∀ r ∈ ν.support, ∀ y ∈ (O' r q s).support, Rel r y.2))
    (P : ProbOracleComp (fun _ : Q => List Bool) α) :
    ∀ s, Pre s → ProbOracleComp.runWith O P s =
      ν.bind (fun r => ProbOracleComp.runWith (O' r) P s) := by
  induction P using ProbOracleComp.induction with
  | pure a => intro s _; simp
  | sample_bind n cont ih =>
    intro s hs
    simp only [ProbOracleComp.runWith_sample_bind]
    rw [PMF.bind_comm ν]
    exact congrArg _ (funext fun i => ih i s hs)
  | query_bind q cont ih =>
    intro s hs
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rcases hpre s hs q with ⟨hag, hkeep⟩ | ⟨hdraw, hrel⟩
    · rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ih y.1 y.2 (hkeep y hy)]
      rw [PMF.bind_comm]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      rw [hag r hr]
    · rw [hdraw, PMF.bind_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
      exact runWith_congr_inv O (O' r) (Rel r) (fun s hs q => hpost r hr s hs q) (cont y.1) y.2
        (hrel r hr y hy)

/-! ### Identical until a flag is raised -/

/-- From a raised flag, an oracle that keeps it raised keeps it raised over a whole run. -/
theorem runWith_flag_mono (O : Q → StateT (σ × Bool) PMF (List Bool))
    (h : ∀ q s, ∀ y ∈ (O q (s, true)).support, y.2.2 = true)
    (P : ProbOracleComp (fun _ : Q => List Bool) α) :
    ∀ s, ∀ x ∈ (ProbOracleComp.runWith O P (s, true)).support, x.2.2 = true := by
  induction P using ProbOracleComp.induction with
  | pure a => intro s x hx; simp at hx; rw [hx]
  | sample_bind n cont ih =>
    intro s x hx
    rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hx
    obtain ⟨i, -, hi⟩ := hx
    exact ih i s x hi
  | query_bind q cont ih =>
    intro s x hx
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have hy2 : y.2 = (y.2.1, true) := Prod.ext rfl (h q s y hy)
    rw [hy2] at hxy
    exact ih y.1 y.2.1 x hxy

/-- **Identical until bad.** Two oracles on flagged states that keep a raised flag, and give the
same probability to every outcome with the flag down from a state with the flag down, give the
same probability to every final outcome with the flag down. -/
theorem runWith_until_bad (O O' : Q → StateT (σ × Bool) PMF (List Bool))
    (hO : ∀ q s, ∀ y ∈ (O q (s, true)).support, y.2.2 = true)
    (hO' : ∀ q s, ∀ y ∈ (O' q (s, true)).support, y.2.2 = true)
    (hag : ∀ q s (y : List Bool × (σ × Bool)), y.2.2 = false → O q (s, false) y = O' q (s, false) y)
    (P : ProbOracleComp (fun _ : Q => List Bool) α) :
    ∀ s (x : α × (σ × Bool)), x.2.2 = false →
      ProbOracleComp.runWith O P (s, false) x = ProbOracleComp.runWith O' P (s, false) x := by
  induction P using ProbOracleComp.induction with
  | pure a => intro s x _; simp
  | sample_bind n cont ih =>
    intro s x hx
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.bind_apply,
      PMF.bind_apply]
    exact tsum_congr fun i => by rw [ih i s x hx]
  | query_bind q cont ih =>
    intro s x hx
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_query, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun y => ?_
    rcases hy : y.2.2 with _ | _
    · have hy2 : y.2 = (y.2.1, false) := Prod.ext rfl hy
      rw [hag q s y hy, hy2, ih y.1 y.2.1 x hx]
    · have hy2 : y.2 = (y.2.1, true) := Prod.ext rfl hy
      have z1 : ProbOracleComp.runWith O (cont y.1) y.2 x = 0 := by
        rw [hy2, PMF.apply_eq_zero_iff]
        intro hm
        have := runWith_flag_mono O hO (cont y.1) y.2.1 x hm
        rw [hx] at this; exact absurd this (by decide)
      have z2 : ProbOracleComp.runWith O' (cont y.1) y.2 x = 0 := by
        rw [hy2, PMF.apply_eq_zero_iff]
        intro hm
        have := runWith_flag_mono O' hO' (cont y.1) y.2.1 x hm
        rw [hx] at this; exact absurd this (by decide)
      rw [z1, z2, mul_zero, mul_zero]

/-- The set of outcomes with the flag raised. -/
def flagged {β : Type} : Set (β × (σ × Bool)) := {x | x.2.2 = true}

/-- Two laws that agree outside `F`: every event has probability at most the other's plus the
probability of `F`. -/
theorem outer_le_add_of_agree {β : Type} (X Y : PMF β) (F : Set β) (h : ∀ x, x ∉ F → X x = Y x)
    (E : Set β) : X.toOuterMeasure E ≤ Y.toOuterMeasure E + X.toOuterMeasure F := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hF : x ∈ F
  · rw [Set.indicator_of_mem hF]
    by_cases hE : x ∈ E
    · rw [Set.indicator_of_mem hE]; exact le_add_self
    · rw [Set.indicator_of_notMem hE]; exact zero_le
  · by_cases hE : x ∈ E
    · rw [Set.indicator_of_mem hE, Set.indicator_of_mem hE, h x hF]; exact le_self_add
    · rw [Set.indicator_of_notMem hE]; exact zero_le

/-- Two laws that agree outside `F` give `F` the same probability. -/
theorem outer_eq_of_agree {β : Type} (X Y : PMF β) (F : Set β) (h : ∀ x, x ∉ F → X x = Y x) :
    X.toOuterMeasure F = Y.toOuterMeasure F := by
  have hc : X.toOuterMeasure Fᶜ = Y.toOuterMeasure Fᶜ := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    by_cases hF : x ∈ F
    · rw [Set.indicator_of_notMem (by simpa using hF), Set.indicator_of_notMem (by simpa using hF)]
    · rw [Set.indicator_of_mem (by simpa using hF), Set.indicator_of_mem (by simpa using hF),
        h x hF]
  have h1 := ElGamal.outer_add_compl X F
  have h2 := ElGamal.outer_add_compl Y F
  rw [hc] at h1
  have hne : Y.toOuterMeasure Fᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (ElGamal.outer_le_one Y Fᶜ)
  rw [← h2] at h1
  exact (ENNReal.add_left_inj hne).mp h1

/-- **The Difference Lemma for laws that agree outside `F`.** -/
theorem close_of_agree {β : Type} (X Y : PMF β) (F : Set β) (h : ∀ x, x ∉ F → X x = Y x)
    (E : Set β) :
    |(X.toOuterMeasure E).toReal - (Y.toOuterMeasure E).toReal| ≤ (Y.toOuterMeasure F).toReal := by
  have fin : ∀ (ρ : PMF β) (G : Set β), ρ.toOuterMeasure G ≠ ⊤ := fun ρ G =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (ElGamal.outer_le_one ρ G)
  have hF := outer_eq_of_agree X Y F h
  have a1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin _ _, fin _ _⟩)
    (outer_le_add_of_agree X Y F h E)
  have a2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin _ _, fin _ _⟩)
    (outer_le_add_of_agree Y X F (fun x hx => (h x hx).symm) E)
  rw [ENNReal.toReal_add (fin _ _) (fin _ _)] at a1 a2
  rw [hF] at a1
  rw [abs_le]; constructor <;> linarith

/-- **The Difference Lemma for oracle games** (Theorem 4.7): under the hypotheses of
`runWith_until_bad`, every event has probabilities within the probability that the flag is raised
(in the second game; it is the same in both). -/
theorem until_bad_close (O O' : Q → StateT (σ × Bool) PMF (List Bool))
    (hO : ∀ q s, ∀ y ∈ (O q (s, true)).support, y.2.2 = true)
    (hO' : ∀ q s, ∀ y ∈ (O' q (s, true)).support, y.2.2 = true)
    (hag : ∀ q s (y : List Bool × (σ × Bool)), y.2.2 = false → O q (s, false) y = O' q (s, false) y)
    (P : ProbOracleComp (fun _ : Q => List Bool) α) (s : σ) (E : Set (α × (σ × Bool))) :
    |((ProbOracleComp.runWith O P (s, false)).toOuterMeasure E).toReal -
        ((ProbOracleComp.runWith O' P (s, false)).toOuterMeasure E).toReal| ≤
      ((ProbOracleComp.runWith O' P (s, false)).toOuterMeasure flagged).toReal := by
  refine close_of_agree _ _ flagged (fun x hx => ?_) E
  have hx' : x.2.2 = false := by simpa [flagged] using hx
  exact runWith_until_bad O O' hO hO' hag P s x hx'

/-- The flag is raised with the same probability in both games. -/
theorem until_bad_flag_eq (O O' : Q → StateT (σ × Bool) PMF (List Bool))
    (hO : ∀ q s, ∀ y ∈ (O q (s, true)).support, y.2.2 = true)
    (hO' : ∀ q s, ∀ y ∈ (O' q (s, true)).support, y.2.2 = true)
    (hag : ∀ q s (y : List Bool × (σ × Bool)), y.2.2 = false → O q (s, false) y = O' q (s, false) y)
    (P : ProbOracleComp (fun _ : Q => List Bool) α) (s : σ) :
    (ProbOracleComp.runWith O P (s, false)).toOuterMeasure flagged =
      (ProbOracleComp.runWith O' P (s, false)).toOuterMeasure flagged := by
  refine outer_eq_of_agree _ _ flagged (fun x hx => ?_)
  have hx' : x.2.2 = false := by simpa [flagged] using hx
  exact runWith_until_bad O O' hO hO' hag P s x hx'

/-- **Forgetting a flag.** If the flagged oracle `O'` answers as `O` and only updates the flag,
the run against `O'` is the run against `O` with a flag added to the final state. -/
theorem runWith_forget (O : Q → StateT σ PMF (List Bool))
    (O' : Q → StateT (σ × Bool) PMF (List Bool))
    (h : ∀ q s f, (O' q (s, f)).map (fun y => (y.1, y.2.1)) = O q s)
    (P : ProbOracleComp (fun _ : Q => List Bool) α) :
    ∀ s f, (ProbOracleComp.runWith O' P (s, f)).map (fun x => (x.1, x.2.1)) =
      ProbOracleComp.runWith O P s := by
  induction P using ProbOracleComp.induction with
  | pure a => intro s f; simp
  | sample_bind n cont ih =>
    intro s f
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg _ (funext fun i => ih i s f)
  | query_bind q cont ih =>
    intro s f
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_query, PMF.map_bind, ← h q s f, PMF.bind_map]
    exact congrArg _ (funext fun y => ih y.1 y.2.1 y.2.2)

/-! ### Statistical steps -/

/-- If `μ ≥ (1 − ε) · ν` pointwise (`0 ≤ ε ≤ 1`), every event after a common kernel has
probabilities within `ε`. -/
theorem close_of_ge {β γ : Type} {μ ν : PMF β} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (h : ∀ a, ENNReal.ofReal (1 - ε) * ν a ≤ μ a) (K : β → PMF γ) (E : Set γ) :
    |((μ.bind K).toOuterMeasure E).toReal - ((ν.bind K).toOuterMeasure E).toReal| ≤ ε := by
  have hb : ∀ F : Set γ,
      ENNReal.ofReal (1 - ε) * (ν.bind K).toOuterMeasure F ≤ (μ.bind K).toOuterMeasure F := by
    intro F
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    rw [← mul_assoc]
    exact mul_le_mul' (h a) le_rfl
  have fin : ∀ (ρ : PMF γ) (F : Set γ), ρ.toOuterMeasure F ≠ ⊤ := fun ρ F =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (ElGamal.outer_le_one ρ F)
  have r : ∀ F : Set γ, (1 - ε) * ((ν.bind K).toOuterMeasure F).toReal ≤
      ((μ.bind K).toOuterMeasure F).toReal := by
    intro F
    have := ENNReal.toReal_mono (fin _ _) (hb F)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this
  have t1 : ((μ.bind K).toOuterMeasure E).toReal + ((μ.bind K).toOuterMeasure Eᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (fin _ _) (fin _ _), ElGamal.outer_add_compl, ENNReal.toReal_one]
  have t2 : ((ν.bind K).toOuterMeasure E).toReal + ((ν.bind K).toOuterMeasure Eᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (fin _ _) (fin _ _), ElGamal.outer_add_compl, ENNReal.toReal_one]
  have r1 := r E
  have r2 := r Eᶜ
  have n1 : 0 ≤ ((ν.bind K).toOuterMeasure E).toReal := ENNReal.toReal_nonneg
  have n2 : 0 ≤ ((ν.bind K).toOuterMeasure Eᶜ).toReal := ENNReal.toReal_nonneg
  rw [abs_le]
  constructor <;> nlinarith

/-- **Averaging.** Mixtures over a common law of components whose probabilities of an event are
within `ε` have probabilities within `ε`. -/
theorem abs_outer_bind_sub_le {β γ : Type} (μ : PMF β) (K K' : β → PMF γ) (E : Set γ) {ε : ℝ}
    (h : ∀ a ∈ μ.support,
      |((K a).toOuterMeasure E).toReal - ((K' a).toOuterMeasure E).toReal| ≤ ε) :
    |((μ.bind K).toOuterMeasure E).toReal - ((μ.bind K').toOuterMeasure E).toReal| ≤ ε := by
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) (h a₀ ha₀)
  have key : ∀ K K' : β → PMF γ, (∀ a ∈ μ.support,
      ((K a).toOuterMeasure E).toReal ≤ ((K' a).toOuterMeasure E).toReal + ε) →
      ((μ.bind K).toOuterMeasure E).toReal ≤ ((μ.bind K').toOuterMeasure E).toReal + ε := by
    intro K K' h
    have fin : ∀ (ρ : PMF γ), ρ.toOuterMeasure E ≠ ⊤ := fun ρ =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (ElGamal.outer_le_one ρ E)
    have h1 : ∀ a ∈ μ.support,
        (K a).toOuterMeasure E ≤ (K' a).toOuterMeasure E + ENNReal.ofReal ε := by
      intro a ha
      rw [← ENNReal.ofReal_toReal (fin (K a)), ← ENNReal.ofReal_toReal (fin (K' a)),
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε]
      exact ENNReal.ofReal_le_ofReal (h a ha)
    have h2 : (μ.bind K).toOuterMeasure E ≤ (μ.bind K').toOuterMeasure E + ENNReal.ofReal ε := by
      rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      calc ∑' a, μ a * (K a).toOuterMeasure E
          ≤ ∑' a, μ a * ((K' a).toOuterMeasure E + ENNReal.ofReal ε) := by
            refine ENNReal.tsum_le_tsum fun a => ?_
            by_cases ha : a ∈ μ.support
            · exact mul_le_mul' le_rfl (h1 a ha)
            · rw [(PMF.apply_eq_zero_iff μ a).mpr ha, zero_mul, zero_mul]
        _ = ∑' a, μ a * (K' a).toOuterMeasure E + ENNReal.ofReal ε := by
            simp only [mul_add]
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have hne : (μ.bind K').toOuterMeasure E + ENNReal.ofReal ε ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨fin _, ENNReal.ofReal_ne_top⟩
    have := ENNReal.toReal_mono hne h2
    rwa [ENNReal.toReal_add (fin _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at this
  rw [abs_le]
  constructor
  · have := key K' K fun a ha => by have := h a ha; rw [abs_le] at this; linarith
    linarith
  · have := key K K' fun a ha => by have := h a ha; rw [abs_le] at this; linarith
    linarith

end CSKit

end Foundations
