import Definitions.Def_Foundations_HybridROMCPA
import Definitions.Def_Foundations_TDF

/-! # Public recognition and query selection for ROM encapsulation
A public recognizable preimage costs no query factor. An unrecognizable
DH coordinate costs one factor of the query budget. Both comparisons
use only the ordinary (unprogrammed) transcript. -/
namespace Foundations.HybridROMExtraction
open SigabaNeo Cslib ROM HybridROMCPA
open scoped ENNReal
abbrev Trace := (Instance × Word) × Word × Bool × ROM.State
def recognized (test : Word → Word → Word → Bool) (z : Trace) :=
  (z.2.2.2.publicLog.find? (test z.1.1.pk z.1.1.header)).getD []

private theorem first_match (test : Word → Bool) (x : Word)
    (spec : ∀ w,test w=true ↔ w=x) : ∀ l : List Word,x∈l → l.find? test = some x := by
  intro l; induction l with
  | nil => simp
  | cons a l ih =>
    intro hx
    by_cases e : a=x
    · subst a; simp [List.find?_cons,(spec x).mpr rfl]
    · have n : test a=false := Bool.eq_false_iff.mpr (fun ha => e ((spec a).mp ha))
      simp only [List.find?_cons,n,Bool.false_eq_true,↓reduceIte]
      exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm e))

noncomputable def recovered (h : ROM.Params) (p : PKE.Params) (μ : PMF Instance)
    (E : DEM) (A : Machine 2) (test : Word → Word → Word → Bool) (b : Bool) :=
  prob (joint h p μ E b A) fun z => recognized test z=z.1.1.secret

theorem recognize_hit (h : ROM.Params) (p : PKE.Params) (μ : PMF Instance)
    (E : DEM) (A : Machine 2) (test : Word → Word → Word → Bool)
    (correct : ∀ a∈μ.support,∀ w,test a.pk a.header w=true ↔ w=a.secret) (b : Bool) :
    hit h p μ E b A ≤ recovered h p μ E A test b := by
  apply ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
  apply PMF.toOuterMeasure_mono
  rintro z ⟨hz,hs⟩
  obtain ⟨r,hr,hs⟩ := (PMF.mem_support_bind_iff ..).mp hs
  obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
  obtain ⟨a,ha,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
  obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  exact congrArg (fun v : Option Word => v.getD []) (first_match _ _ (correct a ha) _ hz)

def ofTDF (a : TDF.Instance) : Instance := ⟨a.pk,a.y,a.x⟩
noncomputable def source (p : TDF.Params) (I : SigabaNeo.Impl TDF.sig) := (TDF.draw p I).map ofTDF

theorem tdf_gap (h : ROM.Params) (p : PKE.Params) (t : TDF.Params) (I : SigabaNeo.Impl TDF.sig)
    (E : DEM) (A : Machine 2) (test : Word → Word → Word → Bool)
    (valid : ∀ a∈(TDF.draw t I).support,a.x.length≤h.maxInput)
    (correct : ∀ a∈(TDF.draw t I).support,∀ w,test a.pk a.y w=true ↔ w=a.x) :
    let μ := source t I
    advantage h p μ E A true ≤ advantage h p μ E A false +
      2 * max (recovered h p μ E A test true) (recovered h p μ E A test false) := by
  intro μ
  apply (challenge_gap h p μ (by
    intro a ha;obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha;exact valid v hv) E A).trans
  gcongr <;> apply recognize_hit <;>
    (intro a ha;obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha;exact correct v hv)

noncomputable def selected (μ : PMF Trace) (j : ℕ) :=
  prob μ fun z => z.2.2.2.publicLog.getD j [] = z.1.1.secret

theorem pick (μ : PMF Trace) (Q : ℕ) (budget : ∀ z∈μ.support,z.2.2.2.publicLog.length≤Q) :
    ∃ j ≤ Q, prob μ (fun z => z.1.1.secret ∈ z.2.2.2.publicLog) ≤ Q*selected μ j := by
  classical
  let event := fun j : ℕ => {z : Trace | z.2.2.2.publicLog.getD j []=z.1.1.secret}
  let score := fun j => μ.toOuterMeasure (event j)
  obtain ⟨j,hj,best⟩ := (Finset.range (Q+1)).exists_max_image score (by simp)
  refine ⟨j,by simpa using Finset.mem_range.mp hj,?_⟩
  have he : μ.toOuterMeasure {z | z.1.1.secret ∈ z.2.2.2.publicLog} ≤ μ.toOuterMeasure (⋃ i : Fin Q,event i) := by
    apply μ.toOuterMeasure_mono
    intro r hr
    obtain ⟨n,hn,eq⟩ := List.getElem_of_mem hr.1
    have len := budget r hr.2
    exact Set.mem_iUnion.mpr ⟨⟨n,by omega⟩,by simpa [event,List.getD_eq_getElem?_getD,hn] using eq⟩
  have bound : μ.toOuterMeasure {z | z.1.1.secret ∈ z.2.2.2.publicLog} ≤ (Q:ℝ≥0∞)*score j := by
    calc _ ≤ _ := he
         _ ≤ ∑' i : Fin Q, μ.toOuterMeasure (event i) := MeasureTheory.measure_iUnion_le _
         _ ≤ ∑' _ : Fin Q, score j := tsum_le_tsum fun i => best i (Finset.mem_range.mpr (by omega))
         _ = _ := by simp
  have fin : score j ≠ ⊤ := Probability.PMF.toOuterMeasure_ne_top _ _ 
  exact (by simpa [prob,selected,score,event] using ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) fin) bound)

end Foundations.HybridROMExtraction
