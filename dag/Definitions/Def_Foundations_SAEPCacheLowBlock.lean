import Definitions.Def_Foundations_SAEPLowBlockLaw
import Definitions.Def_Foundations_SAEPDriverTransfer
import Definitions.Def_Foundations_OAEPCacheAddress

/-! Select a single ROM query after averaging over generated RSA keys and
the hidden uniform padded word. Both mask and checksum addresses can be
handled by stripping a fixed number of leading address bits. -/
namespace Foundations.SAEPCacheLowBlock
open SigabaNeo Cslib ROM RSA SAEPPlusRSA OAEPCacheAddress SAEPBlindedPredictions
open SAEPInstancePredictor
open scoped ENNReal

noncomputable def transcript (rp : RSA.Params) (keys : (primePairs rp.primeBits rp.e).Nonempty)
    (p : ROM.Params) (b : ℕ) (A : Machine 1) : PMF (Word × List Word) :=
  (modLaw rp keys).bind fun pq =>
    let n := pq.1*pq.2
    (uniformWord (n.size-1)).bind fun w =>
      (execution p A (input (W rp) n ((number w)^rp.e%n))).map fun z =>
        (w.drop b,OAEPCacheAddress.keys z.2)

theorem select (rp : RSA.Params) (keys : (primePairs rp.primeBits rp.e).Nonempty)
    (p : ROM.Params) (b k : ℕ) (A : Machine 1) :
    let D := transcript rp keys p b A
    ∃ j≤A.time,D.toOuterMeasure {z | ∃ addr∈z.2,addr.drop k=z.1} ≤
      (A.time:ℝ≥0∞)*D.toOuterMeasure {z | (z.2.getD j []).drop k=z.1} := by
  classical
  intro D
  let event := fun j : ℕ => {z : Word × List Word | (z.2.getD j []).drop k=z.1}
  obtain ⟨j,hj,best⟩ := (Finset.range (A.time+1)).exists_max_image
    (fun i => D.toOuterMeasure (event i)) (by simp)
  refine ⟨j,by simpa using Finset.mem_range.mp hj,?_⟩
  have cover : D.toOuterMeasure {z | ∃ addr∈z.2,addr.drop k=z.1}≤D.toOuterMeasure (⋃ i : Fin A.time,event i) := by
    apply D.toOuterMeasure_mono
    rintro z ⟨⟨addr,mem,eq⟩,hz⟩
    obtain ⟨pq,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨w,_,hw⟩ := (PMF.mem_support_bind_iff ..).mp hr
    obtain ⟨out,hout,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem mem
    have len := budget p A _ out hout
    change i<(OAEPCacheAddress.keys out.2).length at hi
    exact Set.mem_iUnion.mpr ⟨⟨i,by omega⟩,by simpa [event,List.getD_eq_getElem?_getD,hi,he] using eq⟩
  calc _ ≤ _ := cover
       _ ≤ ∑' i : Fin A.time,D.toOuterMeasure (event i) := MeasureTheory.measure_iUnion_le _
       _ ≤ ∑' _ : Fin A.time,D.toOuterMeasure (event j) := tsum_le_tsum (fun i => best i (Finset.mem_range.mpr (by omega)))
       _ = _ := by simp [event]

theorem suffix (w : Word) (b : ℕ) : number (w.drop b)=number w%2^(w.length-b) := by
  simpa using (SAEPTwoBlocks.low_word (w.take b) (w.drop b)).symm

theorem slot (rp : RSA.Params) (keys : (primePairs rp.primeBits rp.e).Nonempty)
    (p : ROM.Params) (b k j : ℕ) (A : Machine 1) :
    let P := SAEPDriverTransfer.predictor rp (solver p A j k)
    (transcript rp keys p b A).toOuterMeasure {z | (z.2.getD j []).drop k=z.1} ≤
      2*((∑' pq,modLaw rp keys pq * SAEPInstanceTransfer.prediction rp b P (pq.1*pq.2))+
        2/(2:ℝ≥0∞)^(rp.primeBits-1)) := by
  intro P
  apply le_trans _ (SAEPLowBlockLaw.generated rp keys b P)
  simp only [transcript,PMF.toOuterMeasure_bind_apply]
  apply tsum_le_tsum;intro pq
  apply mul_le_mul_right
  apply tsum_le_tsum;intro w
  let n := pq.1*pq.2
  by_cases hw : w∈(uniformWord (n.size-1)).support
  · apply mul_le_mul_right
    have len := BitString.length_of_mem_support_uniformList hw
    have low := suffix w b
    rw [len] at low
    simp only [P,SAEPDriverTransfer.predictor,OAEPCacheAddress.law,PMF.map_comp,PMF.toOuterMeasure_map_apply]
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    have image : (((number w : ZMod n)^rp.e)).val=(number w)^rp.e%n := by rw [←ZMod.val_natCast];simp
    change _ ≤ (execution p A (input (W rp) n _)).toOuterMeasure _
    rw [image]
    apply MeasureTheory.OuterMeasure.mono
    intro z hz
    change ((OAEPCacheAddress.keys z.2).getD j []).drop k=w.drop b at hz
    change number (((OAEPCacheAddress.keys z.2).getD j []).drop k)=_
    rw [hz,low]
  · dsimp [n] at hw
    dsimp only
    rw [(PMF.apply_eq_zero_iff ..).mpr hw,zero_mul,zero_mul]

theorem uniform : ∃ C d : ℕ,∀ (rp : RSA.Params) (keys : (primePairs rp.primeBits rp.e).Nonempty)
    (p : ROM.Params) (b k : ℕ) (A : Machine 1),∃ B : Machine,
    B.cost≤C*(1+p.maxInput+p.outLen+A.cost+k)^d ∧
    (transcript rp keys p b A).toOuterMeasure {z | ∃ addr∈z.2,addr.drop k=z.1} ≤
      A.time*(2*((∑' pq,modLaw rp keys pq * SAEPInstanceTransfer.prediction rp b
        (SAEPDriverTransfer.predictor rp B) (pq.1*pq.2))+2/(2:ℝ≥0∞)^(rp.primeBits-1))) := by
  obtain ⟨C,d,cost⟩ := OAEPCacheAddress.uniform
  refine ⟨C,d,?_⟩
  intro rp keys p b k A
  obtain ⟨j,hj,sel⟩ := select rp keys p b k A
  exact ⟨solver p A j k,cost p A j k hj,sel.trans (mul_le_mul_right (slot rp keys p b k j A) _)⟩
end Foundations.SAEPCacheLowBlock
