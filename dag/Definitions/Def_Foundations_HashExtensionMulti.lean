import Definitions.Def_Foundations_HashExtensionSecurity
import Definitions.Def_Foundations_HashPairBudget

/-! # Multi-query bound by testing unordered pairs
This variant of Theorem 7.4 uses an explicit two-query PRF machine for each pair.
It works without a cardinality condition on the union of all message blocks.
The square-root PRF advantage term is charged once per unordered pair. -/
namespace Foundations.HashExtensionPair
open SigabaNeo Cslib PrefixFreePRF HashExtensionBlock MeasureTheory
local instance : MeasurableSpace W := ⊤
local instance : DiscreteMeasurableSpace W := ⟨fun _ => trivial⟩

theorem pairMeasure (p : Params) (I : Impl PRF.sig) (hn : 0<p.blockLen)
    (wf : WellFormed p I) (sec : PrefixFreeSecure p I) (he : extendable p I)
    (a b : Msg) (ha : admissible p a) (hb : admissible p b) (hab : a≠b) :
    (uniformWord p.keyLen).toMeasure.real {k | value p I k a = value p I k b} ≤ errorBound p := by
  have h := pair_bound p I hn wf sec he a b ha hb hab
  rw [pair_eq,HashPairBudget.prob_decide] at h
  exact h

theorem list_bound (p : Params) (I : Impl PRF.sig) (hn : 0<p.blockLen)
    (wf : WellFormed p I) (sec : PrefixFreeSecure p I) (he : extendable p I)
    (ms : List Msg) (hm : ∀ m ∈ ms, admissible p m) (hd : ms.Nodup) :
    (uniformWord p.keyLen).toMeasure.real {k | ¬(ms.map (value p I k)).Nodup} ≤
      (ms.length.choose 2 : ℝ) * (errorBound p) := by
  classical
  let pairs := (Finset.univ : Finset (Fin ms.length × Fin ms.length)).filter (fun x => x.1 < x.2)
  let E := fun x : Fin ms.length × Fin ms.length =>
    {k | value p I k (ms.get x.1) = value p I k (ms.get x.2)}
  have sub : {k | ¬(ms.map (value p I k)).Nodup} ⊆ ⋃ x ∈ pairs, E x := by
    intro k hk
    have noninj : ¬ Function.Injective (fun i : Fin ms.length => value p I k (ms.get i)) := by
      intro hi
      apply hk
      apply List.nodup_iff_injective_get.mpr
      intro i j hij
      have eq := hi (a₁ := i.cast (by simp)) (a₂ := j.cast (by simp)) (by simpa using hij)
      exact Fin.ext (congrArg (fun x : Fin ms.length => x.val) eq)
    unfold Function.Injective at noninj
    push_neg at noninj
    obtain ⟨i,j,he,hij⟩ := noninj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.mem_iUnion₂.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, he⟩
    · exact Set.mem_iUnion₂.mpr ⟨(j,i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, he.symm⟩
  calc
    _ ≤ _ := measureReal_mono (μ := (uniformWord p.keyLen).toMeasure) sub (measure_ne_top _ _)
    _ ≤ _ := measureReal_biUnion_finset_le pairs E
    _ ≤ ∑ _x ∈ pairs, (errorBound p) := by
      refine Finset.sum_le_sum fun x hx => pairMeasure p I hn wf sec he _ _
        (hm _ (List.get_mem ..)) (hm _ (List.get_mem ..)) ?_
      exact fun e => (Finset.mem_filter.mp hx).2.ne (hd.get_inj_iff.mp e)
    _ = _ := by simp [pairs, Fintype.card_product_filter_lt]

noncomputable def listCheck (p : Params) (I : Impl PRF.sig) (ms : List Msg) : PMF Bool := open Classical in
  if (∀ m ∈ ms, admissible p m) ∧ ms.Nodup then
    (uniformWord p.keyLen).map fun k => decide (¬(ms.map (value p I k)).Nodup)
  else PMF.pure false

theorem multi (p : Params) (I : Impl PRF.sig) (hn : 0<p.blockLen)
    (wf : WellFormed p I) (sec : PrefixFreeSecure p I) (he : extendable p I)
    (Q : ℕ) (D : PMF {ms : List Msg // ms.length ≤ Q}) :
    prob (D.bind fun ms => listCheck p I ms.val) (·=true) ≤ (Q.choose 2 : ℝ)*errorBound p := by
  classical
  have pos : 0 ≤ errorBound p := by unfold errorBound; positivity
  apply HashPrediction.mix_le _ _ _ (by positivity)
  rintro ⟨ms,hq⟩
  unfold listCheck
  split
  next h =>
    rw [HashPairBudget.prob_decide]
    exact (list_bound p I hn wf sec he ms h.1 h.2).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose 2 hq) pos)
  next => simp [CarterWegman.prob_true]; positivity

end Foundations.HashExtensionPair
