import Definitions.Def_Foundations_ROMHashImpl

/-! # From a list of oracle queries to a single secret guess
A best fixed index suffices for the factor-Q loss. This works for every query budget, including
zero, without requiring a clocked fair-coin machine to sample a uniform non-dyadic index.
The index is applied to the simulated list of public queries. -/
namespace Foundations.ROMKDF
open SigabaNeo ROM ROMHashImpl
open scoped ENNReal

noncomputable def logJoint (h : ROM.Params) (d : Source) (A : Machine 1) :=
  d.bind fun r => (simulatedList h A r.2).map fun l => (r.1,l)
noncomputable def singleSuccess (h : ROM.Params) (d : Source) (A : Machine 1) (j : ℕ) :=
  prob (logJoint h d A) fun r => r.2.getD j [] = r.1

def Budget (h : ROM.Params) (A : Machine 1) (Q : ℕ) :=
  ∀ leak l, l ∈ (simulatedList h A leak).support → l.length ≤ Q

theorem clock_budget (h : ROM.Params) (A : Machine 1) : Budget h A A.time :=
  simulatedList_length h A

theorem single_bound (h : ROM.Params) (d : Source) (A : Machine 1) (Q : ℕ) (cap : Budget h A Q) :
    ∃ j ≤ Q, listSuccess h A d ≤ Q * singleSuccess h d A j := by
  classical
  let μ := logJoint h d A
  let event := fun j : ℕ => {r : Word × List Word | r.2.getD j [] = r.1}
  let score := fun j => μ.toOuterMeasure (event j)
  obtain ⟨j,hj,best⟩ := (Finset.range (Q+1)).exists_max_image score (by simp)
  refine ⟨j,by simpa using Finset.mem_range.mp hj,?_⟩
  have he : μ.toOuterMeasure {r | r.1 ∈ r.2} ≤ μ.toOuterMeasure (⋃ i : Fin Q, event i) := by
    apply μ.toOuterMeasure_mono
    rintro ⟨secret,l⟩ ⟨hit,hs⟩
    obtain ⟨r,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp hs
    obtain ⟨l',hl,e⟩ := (PMF.mem_support_map_iff ..).mp hr
    cases e
    obtain ⟨n,hn,eq⟩ := List.getElem_of_mem hit
    have len := cap r.2 _ hl
    change n < l.length at hn
    apply Set.mem_iUnion.mpr
    exact ⟨⟨n,by omega⟩,by simpa [event,List.getD_eq_getElem?_getD,hn] using eq⟩
  have hsum : μ.toOuterMeasure {r | r.1 ∈ r.2} ≤ (Q:ℝ≥0∞) * score j := by
    calc _ ≤ _ := he
         _ ≤ ∑' i : Fin Q, μ.toOuterMeasure (event i) := MeasureTheory.measure_iUnion_le _
         _ ≤ ∑' _ : Fin Q, score j := tsum_le_tsum fun i => best i
               (Finset.mem_range.mpr (by omega))
         _ = _ := by simp
  have fin : score j ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have res := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) fin) hsum
  change (μ.toOuterMeasure {r | r.1 ∈ r.2}).toReal ≤ (Q:ℝ) * (score j).toReal
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast] using res
end Foundations.ROMKDF
