import Definitions.Def_Foundations_TripleIdealCipherAdaptiveAtoms

/-! A relative bound on each good transcript gives an additive bound
on every test, including tests of the complementary event. -/
namespace Foundations.TripleIdealCipher.TranscriptDistance
open PermutationDomains Alignment PartialMatch Observed AdaptiveAtoms Cslib.Probability.PMF
theorem relative {T : Type} (μ ν : PMF T) (ε : ℝ) (pos : 0 ≤ ε) (B E : Set T)
    (good : ∀ x ∉ B, (1-ε)*(μ x).toReal ≤ (ν x).toReal) :
    |(μ.toOuterMeasure E).toReal-(ν.toOuterMeasure E).toReal| ≤ ε+(μ.toOuterMeasure B).toReal := by
  classical
  have cap (p : PMF T) (s : Set T) : (p.toOuterMeasure s).toReal ≤ 1 := by
    have h := (p.toOuterMeasure.mono (Set.subset_univ s)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
  by_cases he : 1 ≤ ε
  · apply abs_le.mpr
    constructor <;> linarith [cap μ E,cap ν E,ENNReal.toReal_nonneg (a := μ.toOuterMeasure E),
      ENNReal.toReal_nonneg (a := ν.toOuterMeasure E), ENNReal.toReal_nonneg (a := μ.toOuterMeasure B)]
  let w := ENNReal.ofReal (1-ε)
  have hw : w ≤ 1 := by simp [w,pos]
  have hfin : w ≠ ⊤ := ENNReal.ofReal_ne_top
  have gc (x : T) (hx : x ∉ B) : w*μ x ≤ ν x := by
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hfin (μ.apply_ne_top x)) (ν.apply_ne_top x)).mp
    simpa [w,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith : 0≤1-ε)] using good x hx
  have oneSide (A : Set T) : (μ.toOuterMeasure A).toReal ≤
      (ν.toOuterMeasure A).toReal + (μ.toOuterMeasure B).toReal + ε := by
    have raw : w*μ.toOuterMeasure A ≤ ν.toOuterMeasure A + μ.toOuterMeasure B := by
      simp only [PMF.toOuterMeasure_apply,← ENNReal.tsum_mul_left,← tsum_add]
      apply tsum_le_tsum
      intro x
      by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> simp [Set.indicator_apply,a,b,gc]
      exact (show w * μ x ≤ 1 * μ x by gcongr).trans (by simp)
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _,toOuterMeasure_ne_top _ _⟩) raw
    rw [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _),ENNReal.toReal_mul,
      show w.toReal=1-ε by simp [w,ENNReal.toReal_ofReal (by linarith : 0≤1-ε)]] at h
    nlinarith [mul_le_mul_of_nonneg_left (cap μ A) pos]
  have h₁ := oneSide E
  have h₂ := oneSide Eᶜ
  have h₃ := toOuterMeasure_toReal_add_compl μ E
  have h₄ := toOuterMeasure_toReal_add_compl ν E
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {K X : Type} [DecidableEq K] [Fintype X] [DecidableEq X] [Nonempty X]
theorem conditioned (ks : Fin 3 ↪ K) (S : Equiv.Perm X) (other : Tables K X)
    (ask : Ask (Option K) X) (q : ℕ) (H : ℝ) (test : Set (List (Entry (Option K) X))) :
    let ev (p : Labels (Fin 3) X) := log ask (tables ks S other p) q
    let μ := (uniformOfFintype (Labels (Fin 3) X)).map ev
    let ν := (uniformOfFintype (Labels (Fin 3) X)).map (fun p => ev (fun i => edge p i (rotate i)))
    let B := {t | threePath (records ks S t) ∨ H < ((∑ i, (records ks S t i).card : ℕ):ℝ)}
    |(μ.toOuterMeasure test).toReal-(ν.toOuterMeasure test).toReal| ≤
      2*H^2/Fintype.card X + (μ.toOuterMeasure B).toReal := by
  classical
  dsimp only
  apply relative _ _ _ (by positivity)
  intro t ht
  by_cases reach : ∃ p, log ask (tables ks S other p) q=t
  · obtain ⟨p,rfl⟩ := reach
    have hg := not_or.mp ht
    have cmp := compare_atom ks S other ask q p hg.1
    simp only [uniformOfFintype_map_apply,ENNReal.toReal_div,ENNReal.toReal_natCast,← Nat.card_eq_fintype_card]
    apply le_trans _ cmp
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply sub_le_sub_left
    rw [Nat.card_eq_fintype_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := le_of_not_gt hg.2
    gcongr
  · have zero : ((uniformOfFintype (Labels (Fin 3) X)).map (fun p => log ask (tables ks S other p) q)) t = 0 := by
      apply (PMF.apply_eq_zero_iff ..).mpr
      rintro hm
      simp only [PMF.mem_support_map_iff] at hm
      obtain ⟨p,_,hp⟩ := hm
      exact reach ⟨p,hp⟩
    simp [zero]

end Foundations.TripleIdealCipher.TranscriptDistance
