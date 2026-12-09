import Definitions.Def_Foundations_CommonSuffixTest

/-! # Sharp single-test multi-query bound for prefix-free hashing
For a fixed list of distinct messages, append one fresh block and test all Q
answers for a collision. Its PRF distinguishing term occurs only once. -/
namespace Foundations.CommonSuffixBound
open SigabaNeo Cslib EncodedPRF HashExtensionPair HashExtensionBlock CommonSuffixTest PrefixFreePRF

noncomputable def queries (p : Params) {Q : ℕ} (m : Fin Q → Msg) : Fin Q → Msg :=
  fun i => m i ++ [suffix p.blockLen (List.ofFn m)]

noncomputable def wrapper (p : Params) {Q : ℕ} (m : Fin Q → Msg) : Tree Msg W :=
  collect (List.ofFn (queries p m)) []

theorem win (p : Params) {Q : ℕ} (m : Fin Q → Msg) (g : Msg → W) :
    transcript g (wrapper p m) =
    (decide (¬ Function.Injective (g ∘ queries p m)),List.ofFn (queries p m)) := by
  rw [wrapper,collect_law]
  simp [List.map_ofFn,List.nodup_ofFn]

noncomputable def original (p : Params) (I : Impl PRF.sig) {Q : ℕ} (m : Fin Q → Msg) :=
  prob (uniformWord p.keyLen) (fun k => ¬ Function.Injective (value p I k ∘ m))

noncomputable def real (p : Params) (I : Impl PRF.sig) {Q : ℕ} (m : Fin Q → Msg) :=
  prob (uniformWord p.keyLen) (fun k => (transcript (value p I k) (wrapper p m)).1=true)

noncomputable def independent (n Q : ℕ) :=
  prob (Probability.PMF.uniformOfFintype (Fin Q → ZMod (2^n))) (fun g => ¬ Function.Injective g)

theorem sharp (p : Params) (I : Impl PRF.sig) (he : extendable p I)
    {Q L : ℕ} (m : Fin Q ↪ Msg) (hm : ∀ i, admissible p (m i))
    (hl : ∀ i, (m i).length ≤ L) (space : L*Q < 2^p.blockLen) :
    (∀ i, IsInput p (queries p m i)) ∧ Function.Injective (queries p m) ∧
    (∀ i j, ¬ ProperPrefix (queries p m i) (queries p m j)) ∧
    (∀ g, (transcript g (wrapper p m)).2.length = Q) ∧
    original p I m ≤ |real p I m - independent p.outLen Q| + (Q.choose 2 : ℝ)/2^p.outLen := by
  classical
  let a := suffix p.blockLen (List.ofFn m)
  have spec := suffix_spec p.blockLen L Q (List.ofFn m) (by simp)
    (fun x hx => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact hl i) space
  have al : a.length = p.blockLen := spec.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    refine ⟨by have h := (hm i).2; simpa [queries] using h,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact (hm i).1.2 x h
    · simpa [List.mem_singleton.mp h] using al
  · intro i j eq
    exact m.injective (List.append_cancel_right eq)
  · intro i j
    apply fresh_compatible
    exact spec.2 _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  · intro g; simp [win]
  · have changeEvent : original p I m ≤ real p I m := by
      unfold original real prob
      apply ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      rw [PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply]
      apply ENNReal.tsum_le_tsum
      intro k
      by_cases hk : k ∈ (uniformWord p.keyLen).support
      · have inc (h : ¬ Function.Injective (value p I k ∘ m)) :
            (transcript (value p I k) (wrapper p m)).1=true := by
          rw [win]
          apply decide_eq_true
          intro no
          apply h
          intro i j hij
          apply no
          exact he k (BitString.length_of_mem_support_uniformList hk) _ _ (hm i) (hm j) a al hij
        by_cases ha : Function.Injective (value p I k ∘ m)
        · simp [Set.indicator,ha]
        · simp [Set.indicator,ha,inc ha]
      · simp [Set.indicator,(PMF.apply_eq_zero_iff _ _).mpr hk]
    have hb := ideal (Q := Q) (Y := ZMod (2^p.outLen))
    simp only [ZMod.card,Nat.cast_pow,Nat.cast_ofNat] at hb
    change independent p.outLen Q ≤ _ at hb
    linarith [le_abs_self (real p I m - independent p.outLen Q)]

end Foundations.CommonSuffixBound
