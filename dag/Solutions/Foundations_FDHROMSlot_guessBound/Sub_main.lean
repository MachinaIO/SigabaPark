import Definitions.Def_Foundations_FDHROMSlot

open Foundations SigabaNeo ROM FDHROMSlot
open scoped ENNReal

/-- For every Q-query ROM signature forger one fixed slot captures at least a 1/(Q+1) fraction of its ordinary forgery probability, counting final verification as the extra slot. This identifies the probability loss before compiling the FDH inverter. -/
theorem solution (h : ROM.Params) (p : Signature.Params)
    (i : ROMSignature.Implementation) (A : Machine 2) (Q : ℕ)
    (cap : ∀ r ∈ (experiment h p i A).support, r.2.length ≤ Q) :
    ∃ j : Fin (Q+1), prob (ROMSignature.forgeExp h p i none A) (Signature.Wins p) ≤
      (Q+1 : ℕ) * prob (experiment h p i A) (fun r => Signature.Wins p r.1 ∧ slot r = j.val) := by
  classical
  let μ := experiment h p i A
  let event := fun j : Fin (Q+1) => {r : Signature.Outcome × List Word | Signature.Wins p r.1 ∧ slot r = j.val}
  let score := fun j => μ.toOuterMeasure (event j)
  obtain ⟨j,_,best⟩ := Finset.univ.exists_max_image score Finset.univ_nonempty
  refine ⟨j,?_⟩
  have le : μ.toOuterMeasure {r | Signature.Wins p r.1} ≤ ((Q+1 : ℕ) : ℝ≥0∞) * score j := by
    calc _ ≤ μ.toOuterMeasure (⋃ k, event k) := by
              apply μ.toOuterMeasure_mono
              intro r hr
              apply Set.mem_iUnion.mpr
              exact ⟨⟨slot r,Nat.lt_succ_of_le ((slot_le r).trans (cap r hr.2))⟩,hr.1,rfl⟩
         _ ≤ ∑' k, μ.toOuterMeasure (event k) := MeasureTheory.measure_iUnion_le _
         _ ≤ ∑' _ : Fin (Q+1), score j := tsum_le_tsum fun k => best k (Finset.mem_univ _)
         _ = _ := by simp
  have fin := Cslib.Probability.PMF.toOuterMeasure_ne_top μ (event j)
  have bound := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) fin) le
  rw [← marginal,prob,PMF.toOuterMeasure_map_apply]
  change (μ.toOuterMeasure {r | Signature.Wins p r.1}).toReal ≤ (↑(Q+1 : ℕ) : ℝ) * (score j).toReal
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast] using bound
