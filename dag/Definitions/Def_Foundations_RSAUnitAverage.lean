import Definitions.Def_Foundations_Impl_RSAHashUnitBridge

/-! # Exact averaging for unit and all-residue RSA inversion
Boneh–Shoup Theorem 10.5, p. 416. An inverter that preserves success on
units and always succeeds on the complement has no success loss. The proof
compares failure mass separately at every RSA modulus.
-/
namespace Foundations.RSAUnitAverage
open SigabaNeo Cslib RSA RSAHashBridge RSATDF
open scoped ENNReal

noncomputable def gain (rp : RSA.Params) (M : Machine) (n x : ℕ) :=
  (M.run (rsaWord rp n (x^rp.e%n))) (natWord (2*rp.primeBits) x)

noncomputable def mean (μ : PMF ℕ) (f : ℕ → ℝ≥0∞) := ∑' x,μ x*f x

theorem mean_le (μ : PMF ℕ) (f : ℕ → ℝ≥0∞) (h : ∀ x,f x ≤ 1) : mean μ f ≤ 1 := by
  calc _ ≤ ∑' x,μ x := ENNReal.tsum_le_tsum (fun x => mul_le_of_le_one_right (by positivity) (h x))
       _ = _ := μ.tsum_coe

theorem total (μ : PMF ℕ) (f : ℕ → ℝ≥0∞) (h : ∀ x,f x ≤ 1) :
    mean μ f + mean μ (fun x => 1-f x) = 1 := by
  unfold mean
  rw [← ENNReal.tsum_add]
  calc _ = ∑' x, μ x := tsum_congr (fun x => by rw [← mul_add,add_tsub_cancel_of_le (h x),mul_one])
       _ = _ := μ.tsum_coe

theorem unit_dom {n x : ℕ} (hn : 1<n) (hx : x<n) (hc : x.Coprime n) :
    uniformBelow n x ≤ uniformUnit n x := by
  rw [uniformBelow_apply_of_lt hx,uniformUnit,dif_pos hn,Probability.PMF.uniformOfFinset_apply,
    if_pos (show x ∈ units n from Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx,hc.symm⟩)]
  apply ENNReal.inv_le_inv.mpr
  exact_mod_cast (Finset.card_filter_le (Finset.range n) (n.Coprime ·)).trans_eq (Finset.card_range n)

theorem modulus {n : ℕ} (hn : 1<n) (a b : ℕ → ℝ≥0∞) (ha : ∀ x,a x ≤ 1) (hb : ∀ x,b x ≤ 1)
    (hu : ∀ x<n,x.Coprime n → a x ≤ b x) (hf : ∀ x<n,¬ x.Coprime n → b x=1) :
    mean (uniformUnit n) a ≤ mean (uniformBelow n) b := by
  have fail : mean (uniformBelow n) (fun x => 1-b x) ≤ mean (uniformUnit n) (fun x => 1-a x) := by
    apply ENNReal.tsum_le_tsum
    intro x
    by_cases hx : x<n
    · by_cases hc : x.Coprime n
      · exact mul_le_mul' (unit_dom hn hx hc) (tsub_le_tsub_left (hu x hx hc) 1)
      · simp [hf x hx hc]
    · rw [uniformBelow_eq (by omega : 1≤n),Probability.PMF.uniformOfFinset_apply,if_neg (by simpa using hx)]
      simp
  have t1 := total (uniformUnit n) a ha
  have t2 := total (uniformBelow n) b hb
  have finite : ∀ μ f, (∀ x,f x≤1) → mean μ f ≠ ⊤ :=
    fun μ f h => ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le μ f h)
  have fa := finite (uniformUnit n) _ ha
  have fb := finite (uniformBelow n) _ hb
  have fc := finite (uniformUnit n) (fun x => 1-a x) (fun _ => tsub_le_self)
  have fd := finite (uniformBelow n) (fun x => 1-b x) (fun _ => tsub_le_self)
  apply (ENNReal.toReal_le_toReal fa fb).mp
  have t1' := congrArg ENNReal.toReal t1
  have t2' := congrArg ENNReal.toReal t2
  rw [ENNReal.toReal_add fa fc] at t1'
  rw [ENNReal.toReal_add fb fd] at t2'
  linarith [ENNReal.toReal_mono fc fail]

theorem compare (rp : RSA.Params) (h : (primePairs rp.primeBits rp.e).Nonempty) (A B : Machine)
    (hu : ∀ pq ∈ primePairs rp.primeBits rp.e, ∀ x<pq.1*pq.2,x.Coprime (pq.1*pq.2) →
      gain rp A (pq.1*pq.2) x ≤ gain rp B (pq.1*pq.2) x)
    (hf : ∀ pq ∈ primePairs rp.primeBits rp.e, ∀ x<pq.1*pq.2,¬ x.Coprime (pq.1*pq.2) →
      gain rp B (pq.1*pq.2) x = 1) :
    A.solveProb (instances rp h) ≤ B.solveProb (rsaInstances rp) := by
  let G (M : Machine) (z : List Bool × Set (List Bool)) := (M.run z.1).toOuterMeasure z.2
  have hfin : (∑' z,rsaInstances rp z*G B z) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc _ ≤ ∑' z,rsaInstances rp z := ENNReal.tsum_le_tsum (fun z => mul_le_of_le_one_right (by positivity)
          ((B.run z.1).toOuterMeasure.mono (Set.subset_univ _) |>.trans_eq
            (((B.run z.1).toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _))))
         _ = _ := PMF.tsum_coe _
  apply ENNReal.toReal_mono hfin
  change (∑' z, instances rp h z*G A z) ≤ ∑' z,rsaInstances rp z*G B z
  rw [instances,rsaInstances,dif_pos h,NumberKit.tsum_bind_mul,NumberKit.tsum_bind_mul]
  apply ENNReal.tsum_le_tsum
  intro pq
  by_cases hpq : pq ∈ (modLaw rp h).support
  · have hmem : pq ∈ primePairs rp.primeBits rp.e := by simpa [modLaw,Probability.PMF.mem_support_uniformOfFinset_iff] using hpq
    obtain ⟨hp,hq,-⟩ := MachAssembly.primePairs_facts hmem
    rw [NumberKit.tsum_map_mul,NumberKit.tsum_map_mul]
    apply mul_le_mul_of_nonneg_left _ bot_le
    simp only [G,PMF.toOuterMeasure_apply_singleton]
    exact modulus (by nlinarith [hp.two_le,hq.two_le]) (gain rp A _) (gain rp B _)
      (fun _ => PMF.coe_le_one _ _) (fun _ => PMF.coe_le_one _ _) (hu _ hmem) (hf _ hmem)
  · simp [(PMF.apply_eq_zero_iff ..).2 hpq]

end Foundations.RSAUnitAverage
