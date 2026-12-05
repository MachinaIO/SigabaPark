import Definitions.Def_Foundations_FSSoundOnlineBudget

/-! Sharp query loss for an explicitly indexed family of physical online
dispatchers. The pigeonhole step selects one native machine for a given
adversary and test, including the last verifier probe. -/
namespace Foundations.FSSoundExactSlot
open Cslib SigabaNeo ROM SigmaProtocol FSSavedRun FSHistorySound FSSoundDispatch FiatShamirROMSound FSFinalPort FSOnlineBound
open scoped ENNReal
theorem fixedLaw (h : ROM.Params) (A : Machine 1) (x : Word) (j : ℕ) :
    (FSOnlineSound.fixed h A j).runWith (FSOnlineSound.service h A (fun _ => uniformWord h.outLen)) x (empty,none) =
    (walk (O h) (client A x) empty).map (fun t => (pack t.1.1,t.1.2,pick h t j none)) := by
  rw [FSOnlineSound.run]
  have e := trace h j (client A x) ⟨j+1,by omega⟩ (empty,none)
  have mapped := congrArg (PMF.map (fun r : Candidate × St => ((pack r.1).take (cap h A),r.2))) e
  simp only [PMF.map_comp,Function.comp_def,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel] at mapped
  apply mapped.trans;apply Probability.PMF.map_congr_on_support;intro t ht
  have ht' : t.1 ∈ (execution h A x).support := by
    rw [show execution h A x=(walk (O h) (client A x) empty).map Prod.fst from (erase ..).symm]
    exact (PMF.mem_support_map_iff ..).mpr ⟨t,ht,rfl⟩
  simp [List.take_of_length_le (packed_bound h A x _ ht')]

private theorem witnessQ (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (A : Machine 1) (x : Word) (t : Hist) (ht : t ∈ (walk (O h) (client A x) empty).support)
    (win : forgery h R p I t.1.1) (m : ℕ) (bounded : (client A x).IsQueryBounded m) :
    ∃ j : Fin m,(pack t.1.1,t.1.2,pick h t j.val none) ∈ wins R p I := by
  have inExec : t.1 ∈ (execution h A x).support := by
    rw [show execution h A x=(walk (O h) (client A x) empty).map Prod.fst from (erase ..).symm]
    exact (PMF.mem_support_map_iff ..).mpr ⟨t,ht,rfl⟩
  cases eq : t.1.1 with
  | none => simp [eq,forgery] at win
  | some yz =>
    obtain ⟨yw,k,z,c⟩ := yz;rw [eq] at win
    obtain ⟨fit,y,rfl,bad,hc,acc⟩ := win
    have tab := member h A x _ inExec eq fit
    obtain old | ⟨fr,mem,addr,ans,ok⟩ := origin h _ _ t ht _ _ tab
    · cases old
    · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
      have bound := length_le (O h) bounded empty t ht
      have := (List.getElem?_eq_some_iff.mp hi).1
      exact ⟨⟨i,by omega⟩,y,k,z,c,rfl,by simp [pick,hi,ok,addr,ans],bad,hc,acc⟩

theorem sharp (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (params : NIProof.Params) (J : ROMNIProof.Implementation) (law : FiatShamirROMVerifierLaw.Law h R p I params J)
    (len : h.outLen=p.chalLen) (A : Machine 1) (Q : ℕ)
    (budget : (A.machine.runOracle A.time (NIProof.paramsWord R params)).IsQueryBounded Q) :
    ∃ j : Fin (Q+1), let B := FSOnlineSound.fixed h A j.val
      B.cost ≤ 100*(Q+2)^2*((FSFinalPort.cap h A+29)*(2*(A.time+2)^2*A.cost)) ∧
      (ROMNIProof.experiment h R params J A).toOuterMeasure {r | r.2=[true] ∧ ∃ y : R.Y, r.1=some (R.encY y) ∧ ¬R.InL y} ≤
      (Q+1 : ℕ)*((B.runWith (FSOnlineSound.service h A (fun _ => uniformWord p.chalLen))
        (NIProof.paramsWord R params) (empty,none)).toOuterMeasure (wins R p I)) := by
  classical
  let w := NIProof.paramsWord R params
  let μ := walk (O h) (client A w) empty
  let f := fun (j : Fin (Q+1)) (t : Hist) => (pack t.1.1,t.1.2,pick h t j.val none)
  have bounded : (client A w).IsQueryBounded (Q+1) := by
    apply OracleComp.IsCostBounded.bind budget
    intro out
    split
    · exact OracleComp.IsCostBounded.pure ..
    · exact OracleComp.IsCostBounded.bind (m := 0) (ProbOracleComp.IsQueryBounded.query _) (fun _ => OracleComp.IsCostBounded.pure ..)
  have lift : (execution h A w).toOuterMeasure {r | forgery h R p I r.1} ≤
      μ.toOuterMeasure (⋃ j : Fin (Q+1),f j ⁻¹' wins R p I) := by
    rw [show execution h A w=μ.map Prod.fst from (erase ..).symm,PMF.toOuterMeasure_map_apply]
    rw [PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply]
    apply ENNReal.tsum_le_tsum;intro t
    by_cases ht : t ∈ μ.support
    · by_cases win : forgery h R p I t.1.1
      · obtain ⟨j,hj⟩ := witnessQ h R p I A w t ht win (Q+1) bounded
        rw [Set.indicator_of_mem (show t ∈ Prod.fst ⁻¹' {r | forgery h R p I r.1} from win),
          Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨j,hj⟩)]
      · rw [Set.indicator_of_notMem (show t ∉ Prod.fst ⁻¹' {r | forgery h R p I r.1} from win)]
        exact bot_le
    · have z : μ t=0 := (PMF.apply_eq_zero_iff ..).mpr ht
      apply le_trans (b := 0) _ bot_le
      unfold Set.indicator
      split <;> simp [z]
  let W (i : Fin (Q+1)) := μ.toOuterMeasure (f i ⁻¹' wins R p I)
  obtain ⟨j,_,maximal⟩ := Finset.exists_max_image Finset.univ W Finset.univ_nonempty
  refine ⟨j,?_,?_⟩
  · apply (FSPhaseDispatch.cost j.val 0 (FSFinalPort.machine h A)).trans
    have hj := j.isLt
    apply Nat.mul_le_mul _ (FSFinalPort.cost ..)
    gcongr <;> omega
  · rw [FiatShamirROMVerifierLaw.experiment h R p I params J law A,←len,fixedLaw,PMF.toOuterMeasure_map_apply]
    apply (lift.trans (MeasureTheory.measure_iUnion_le _)).trans
    rw [tsum_fintype]
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => maximal i (Finset.mem_univ _))).trans_eq
    simp [W,f,μ,w]

end Foundations.FSSoundExactSlot
