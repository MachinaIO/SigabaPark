import Definitions.Def_Foundations_CommonSuffixExperiments

/-! # Sharp single-machine multi-query reduction for an extendable prefix-free PRF -/
namespace Foundations.CommonSuffixSecurity
open SigabaNeo SigabaNeo.Tape Cslib PrefixFreePRF HashExtensionBlock CommonSuffixBound
open HashExtensionPair (admissible extendable value)
open CommonSuffixMachine (probe draws)
open CommonSuffixExperiments (accept birthday real_draws)

noncomputable def budget (p : Params) (ms : List Msg) :=
  let xs := ms.map encodeTuple
  let n := p.outLen
  let R := PRFOutputBlocks.Schedule.handler (FixedScheduleMachine.capacity xs n) n xs
  let P := MultiReplyCollision.check n (MultiReplyCollision.pairs ms.length)
  (InlineFwd.fwdFactor0 (fun _ : Fin 1 => R) R.time (xs.length*n) 0 * InlineFwd.wsFactor 0) *
    (QFetchU.factor 0 0 (xs.length*n) * ((GGMHM.KM + 6*3^42*65*241)*(ms.length*n+P.pcount+2)^2))

theorem cost (p : Params) (ms : List Msg) : (probe p ms).cost ≤ budget p ms := by
  apply (FixedScheduleMachine.scan_cost ..).trans
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact GlueP.cost_boundedM_le _ (MultiReplyCollision.flags ..).1 _

theorem result (p : Params) (I : Impl PRF.sig) (hw : WellFormed p I) (hs : PrefixFreeSecure p I)
    (he : extendable p I) {Q L : ℕ} (m : Fin Q ↪ Msg) (hm : ∀ i, admissible p (m i))
    (hl : ∀ i, (m i).length ≤ L) (space : L*Q < 2^p.blockLen) :
    let ms := List.ofFn (queries p m)
    original p I m ≤ Real.sqrt ((budget p ms : ℝ)/2^p.secBits) + (Q.choose 2 : ℝ)/2^p.outLen := by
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
  have h := hs (probe p ms)
  change (2:ℝ)^p.secBits*(r-i)^2 ≤ _ at h
  have sq : (r-i)^2 ≤ (budget p ms:ℝ)/2^p.secBits := (le_div_iff₀ (by positivity)).mpr (by
    rw [mul_comm]; exact h.trans (by exact_mod_cast cost p ms))
  have root := Real.sqrt_le_sqrt sq
  rw [Real.sqrt_sq_eq_abs] at root
  change _ ≤ Real.sqrt ((budget p ms:ℝ)/_) + _
  linarith [le_abs_self (r-i)]

end Foundations.CommonSuffixSecurity
