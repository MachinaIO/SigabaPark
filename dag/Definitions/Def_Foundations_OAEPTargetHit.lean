import Definitions.Def_Foundations_OAEPCacheAddress
import Definitions.Def_Foundations_OAEPGuardedCompletion
/-! An occurrence of the hidden challenge address anywhere in the shared
transcript yields an actual partial one-way inverter for the same TDF
draw. One fixed index works after averaging over keys and all executions. -/
namespace Foundations.OAEPTargetHit
open SigabaNeo Cslib ROM OAEPGuardedGame OAEPCacheAddress
open scoped ENNReal

noncomputable def joint (p : ROM.Params) (μ : PMF (Word × Word)) (A : Machine 1) :=
  μ.bind fun z => (execution p A z.1).map (fun r => (z.2,keys r.2))

theorem select (p : ROM.Params) (μ : PMF (Word × Word)) (A : Machine 1) :
    ∃ j≤A.time, (joint p μ A).toOuterMeasure {z | z.1∈z.2} ≤
      (A.time:ℝ≥0∞)*(joint p μ A).toOuterMeasure {z | z.2.getD j []=z.1} := by
  classical
  let L := joint p μ A
  let event := fun j : ℕ => {z : Word × List Word | z.2.getD j []=z.1}
  obtain ⟨j,hj,best⟩ := (Finset.range (A.time+1)).exists_max_image
    (fun i => L.toOuterMeasure (event i)) (by simp)
  refine ⟨j,by simpa using Finset.mem_range.mp hj,?_⟩
  have cover : L.toOuterMeasure {z | z.1∈z.2}≤L.toOuterMeasure (⋃ i : Fin A.time,event i) := by
    apply L.toOuterMeasure_mono
    intro v hv
    obtain ⟨z,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp hv.2
    obtain ⟨r,inRun,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hv.1
    have len := budget p A z.1 r inRun
    exact Set.mem_iUnion.mpr ⟨⟨i,by change i<(keys r.2).length at hi;omega⟩,
      by simpa [event,List.getD_eq_getElem?_getD,hi] using eq⟩
  calc _ ≤ _ := cover
       _ ≤ ∑' i : Fin A.time,L.toOuterMeasure (event i) := MeasureTheory.measure_iUnion_le _
       _ ≤ ∑' _ : Fin A.time,L.toOuterMeasure (event j) :=
          tsum_le_tsum (fun i => best i (Finset.mem_range.mpr (by omega)))
       _ = _ := by simp [L,event]

noncomputable def inputs (D : Trapdoor) (target : TDF.Instance → Word) :=
  (TDF.draw D.t D.impl).map fun t => (TDF.view D.t t,target t)

theorem to_partial (p : ROM.Params) (D : Trapdoor) (A : Machine 1) (k : ℕ)
    (f : Word → Word) (target : TDF.Instance → Word)
    (decode : ∀ t∈(TDF.draw D.t D.impl).support,(target t).drop k=f t.x) :
    ∃ j≤A.time, prob (joint p (inputs D target) A) (fun z => z.1∈z.2) ≤
      A.time*TDF.powAdv f D.t D.impl (solver p A j k) := by
  obtain ⟨j,hj,sel⟩ := select p (inputs D target) A
  refine ⟨j,hj,?_⟩
  have point : (joint p (inputs D target) A).toOuterMeasure {z | z.2.getD j []=z.1} ≤
      (TDF.powGame f D.t D.impl (solver p A j k)).toOuterMeasure {z | z.1=z.2} := by
    simp only [joint,inputs,PMF.bind_map,TDF.powGame,law,PMF.map_comp,PMF.toOuterMeasure_bind_apply]
    apply tsum_le_tsum;intro t
    by_cases supported : t∈(TDF.draw D.t D.impl).support
    · apply mul_le_mul_right
      simp only [Function.comp_apply,PMF.toOuterMeasure_map_apply]
      apply MeasureTheory.OuterMeasure.mono
      intro z hz
      change (keys z.2).getD j []=target t at hz
      change ((keys z.2).getD j []).drop k=f t.x
      rw [hz,decode t supported]
    · simp [(PMF.apply_eq_zero_iff ..).mpr supported]
  have bd := sel.trans (mul_le_mul_right point _)
  have out := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Probability.PMF.toOuterMeasure_ne_top _ _)) bd
  simpa only [prob,TDF.powAdv,ENNReal.toReal_mul,ENNReal.toReal_natCast] using out

theorem guarded (f : Format) (D : Trapdoor) (A : Machine 1) :
    let p := OAEPMaskingROM.params f.h f.z
    let right := List.drop (8+f.h) (α := Bool)
    ∃ j≤A.time,prob (joint p (inputs D (fun t => true::right t.x)) A) (fun z => z.1∈z.2) ≤
      A.time*TDF.powAdv right D.t D.impl (solver p A j 1) := by
  intro p right
  exact to_partial p D A 1 right (fun t => true::right t.x) (by intros;rfl)

theorem uniform : ∃ C d : ℕ,∀ (f : Format) (D : Trapdoor) (A : Machine 1),
    let p := OAEPMaskingROM.params f.h f.z
    let right := List.drop (8+f.h) (α := Bool)
    ∃ B : Machine,B.cost≤C*(1+f.h+f.z+A.cost)^d ∧
      prob (joint p (inputs D (fun t => true::right t.x)) A) (fun z => z.1∈z.2) ≤
        A.time*TDF.powAdv right D.t D.impl B := by
  obtain ⟨K,d,bound⟩ := OAEPCacheAddress.uniform
  refine ⟨K*4^d,d,?_⟩
  intro f D A p right
  obtain ⟨j,hj,h⟩ := guarded f D A
  refine ⟨solver p A j 1,?_,h⟩
  have size : 1+p.maxInput+p.outLen+A.cost+1≤4*(1+f.h+f.z+A.cost) := by
    dsimp [p,OAEPMaskingROM.params];omega
  exact ((bound p A j 1 hj).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size d))).trans_eq (by rw [mul_pow,Nat.mul_assoc])
end Foundations.OAEPTargetHit
