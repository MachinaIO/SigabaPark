import Definitions.Def_Foundations_SuffixHybridSlots
import Definitions.Def_Foundations_IteratedHashSuffix

/-! The two telescopes for the common-suffix schedule have exactly L+1 levels
and at most Q active slots per level. A zero-sized batch has zero gap. -/
namespace Foundations.SuffixQueryCoefficient
open SigabaNeo Cslib Cascade NMAC PrefixFreePRF
open HashExtensionBlock CommonSuffixBound HashExtensionPair CommonSuffixMachine CommonSuffixExperiments
abbrev W := List Bool
noncomputable def mass (d : PMF W) := (d [true]).toReal
theorem telescope (v : ℕ → ℝ) (d : ℝ) (N : ℕ)
    (h : ∀ i<N, |v i-v (i+1)|≤d) : |v 0-v N|≤(N:ℝ)*d := by
  induction N with
  | zero => simp
  | succ N ih =>
    have a := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have b := h N (Nat.lt_succ_self N)
    have c := abs_sub_le (v 0) (v N) (v (N+1))
    push_cast
    linarith
theorem schedule (p : PRF.Params) (ell bits : ℕ) (F : W → W → W) (xs : List W)
    (out : ℕ) (C : Machine) (d : ℝ) (hd : 0≤d) :
    let A := FixedScheduleMachine.scan xs out C
    (∀ j<ell, ∀ i<min xs.length A.time,
      |mass (mix p ell bits F A j i)-mass (mix p ell bits F A j (i+1))|≤d) →
      |mass (hyb p ell bits F A 0)-mass (hyb p ell bits F A ell)|≤
        (ell:ℝ)*xs.length*d := by
  intro A h
  have level (j : ℕ) (hj : j<ell) := telescope (fun i => mass (mix p ell bits F A j i))
    d (min xs.length A.time) (h j hj)
  have step (j : ℕ) (hj : j<ell) : |mass (hyb p ell bits F A j)-mass (hyb p ell bits F A (j+1))|≤(xs.length:ℝ)*d := by
    have eq : mix p ell bits F A j (min xs.length A.time)=hyb p ell bits F A (j+1) := by
      by_cases hle : xs.length≤A.time
      · rw [min_eq_left hle]; exact SuffixHybridSlots.top .. 
      · rw [min_eq_right (by omega : A.time≤xs.length)]; exact mix_top _ _ _ _ _ _ _ le_rfl
    have v := level j hj
    rw [mix_zero,eq] at v
    exact v.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left xs.length A.time) hd)
  simpa only [mul_assoc] using telescope (fun j => mass (hyb p ell bits F A j)) _ ell step
theorem transfer (p : Params) (I : Impl PRF.sig) (hw : WellFormed p I)
    (he : extendable p I) {Q L : ℕ} (m : Fin Q ↪ Msg) (hm : ∀ i, admissible p (m i))
    (hl : ∀ i, (m i).length ≤ L) (space : L*Q < 2^p.blockLen) :
    let ms := List.ofFn (queries p m)
    original p I m ≤ |outputsOne (pfExp p (realFun p I) (probe p ms))-outputsOne (pfExp p (idealFun p) (probe p ms))| + (Q.choose 2 : ℝ)/2^p.outLen := by
  classical
  let ms := List.ofFn (queries p m)
  have ⟨val,inj,pf,_,_⟩ := sharp p I he m hm hl space
  have valid : ∀ a∈ms, a≠[] ∧ IsInput p a := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨by simp [queries],val i⟩
  have uniq : ms.Nodup := List.nodup_ofFn.mpr inj
  have comp : ∀ a∈ms,∀ b∈ms,¬ProperPrefix a b := by
    intro a ha b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    exact pf i j
  let r := outputsOne (pfExp p (realFun p I) (probe p ms))
  let i := outputsOne (pfExp p (idealFun p) (probe p ms))
  have ir : i ≤ (Q.choose 2:ℝ)/2^p.outLen := by simpa only [ms,List.length_ofFn] using birthday p ms valid uniq comp
  have realLaw : r = prob (uniformWord p.keyLen) (fun k => ¬ Function.Injective (value p I k ∘ queries p m)) := by
    unfold r
    rw [accept p _ ms valid uniq comp (by
      intro g hg m h y hy
      obtain ⟨k,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
      exact hw _ _ (BitString.length_of_mem_support_uniformList hk) (valid m h).2 _ hy),
      realFun,PMF.bind_map]
    simp only [Function.comp_def,real_draws,PMF.pure_map,ms,List.map_ofFn,List.nodup_ofFn]
    change (((uniformWord p.keyLen).bind (PMF.pure ∘ _)) true).toReal = _
    rw [PMF.bind_pure_comp]
    unfold prob
    rw [←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    simp [Set.preimage]
  have inc : original p I m ≤ r := by
    rw [realLaw]
    unfold original prob
    apply ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    rw [PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply]
    apply ENNReal.tsum_le_tsum
    intro k
    by_cases hk : k∈(uniformWord p.keyLen).support
    · have hd : Function.Injective (value p I k ∘ queries p m) → Function.Injective (value p I k ∘ m) := by
        intro hu i j hij
        apply hu
        exact he k (BitString.length_of_mem_support_uniformList hk) _ _ (hm i) (hm j) _
          (CommonSuffixTest.suffix_spec _ L Q (List.ofFn m) (by simp)
            (fun x hx => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact hl i) space).1 hij
      by_cases h : Function.Injective (value p I k ∘ queries p m)
      · simp [Set.indicator,h,hd h]
      · simp [Set.indicator,h]; split <;> simp
    · simp [Set.indicator,(PMF.apply_eq_zero_iff _ _).mpr hk]
  change _ ≤ |r-i| + _
  linarith [le_abs_self (r-i)]
end Foundations.SuffixQueryCoefficient
