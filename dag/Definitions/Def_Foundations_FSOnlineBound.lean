import Definitions.Def_Foundations_FSOnlineSound

/-! # ROM soundness against the physical, randomly indexed online dispatcher
The success event checks the externally submitted address, the single
verifier reply, and the native output. A winning false statement has a
first fresh query at one of the dyadic slots, including the final service.
The loss is ceil(log2(time+1)) bits and the client has a uniform polynomial
transition-table and clock bound. -/
namespace Foundations.FSOnlineBound
open Cslib SigabaNeo ROM SigmaProtocol FSSavedRun FSHistorySound FSSoundDispatch FiatShamirROMSound FSFinalPort
open scoped ENNReal
def wins (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) : Set (Word × St) :=
  {v | ∃ y : R.Y, ∃ t z c, v.1=pack (some (R.encY y,t,z,c)) ∧ v.2.2=some (encodeTuple [R.encY y,t],c) ∧
    ¬ R.InL y ∧ IsChal p c ∧ Accepting p I y t c z}

variable (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
theorem witness (A : Machine 1) (x : Word) (t : Hist) (ht : t ∈ (walk (O h) (client A x) empty).support)
    (win : forgery h R p I t.1.1) (m : ℕ) (cover : A.time+1≤m) :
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
      have bound := length_le (O h) (client_bounded A x) empty t ht
      have := (List.getElem?_eq_some_iff.mp hi).1
      exact ⟨⟨i,by omega⟩,y,k,z,c,rfl,by simp [pick,hi,ok,addr,ans],bad,hc,acc⟩

theorem stable (params : NIProof.Params) (J : ROMNIProof.Implementation)
    (law : FiatShamirROMVerifierLaw.Law h R p I params J) (len : h.outLen=p.chalLen) (A : Machine 1) :
    let k := Nat.clog 2 (A.time+1)
    (ROMNIProof.experiment h R params J A).toOuterMeasure {r | r.2=[true] ∧ ∃ y : R.Y, r.1=some (R.encY y) ∧ ¬R.InL y} ≤
      (2^k : ℕ)*((FSOnlineSound.machine h A k).runWith
        (FSOnlineSound.service h A (fun _ => uniformWord p.chalLen)) (NIProof.paramsWord R params) (empty,none)).toOuterMeasure
        (wins R p I) := by
  intro k
  let w := NIProof.paramsWord R params
  let μ := walk (O h) (client A w) empty
  let f := fun (j : Fin (2^k)) (t : Hist) => (pack t.1.1,t.1.2,pick h t j.val none)
  have log := FSOnlineSound.history h A k w
  rw [len] at log
  rw [FiatShamirROMVerifierLaw.experiment h R p I params J law A,log]
  have lift : (execution h A w).toOuterMeasure {r | forgery h R p I r.1} ≤
      μ.toOuterMeasure (⋃ j : Fin (2^k),f j ⁻¹' wins R p I) := by
    rw [show execution h A w=μ.map Prod.fst from (erase ..).symm,PMF.toOuterMeasure_map_apply]
    rw [PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply]
    apply ENNReal.tsum_le_tsum;intro t
    by_cases ht : t ∈ μ.support
    · by_cases win : forgery h R p I t.1.1
      · obtain ⟨j,hj⟩ := witness h R p I A w t ht win (2^k) (Nat.le_pow_clog one_lt_two _)
        rw [Set.indicator_of_mem (show t ∈ Prod.fst ⁻¹' {r | forgery h R p I r.1} from win),
          Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨j,hj⟩)]
      · rw [Set.indicator_of_notMem (show t ∉ Prod.fst ⁻¹' {r | forgery h R p I r.1} from win)]
        exact bot_le
    · have z : μ t=0 := (PMF.apply_eq_zero_iff ..).mpr ht
      apply le_trans (b := 0) _ bot_le
      unfold Set.indicator
      split <;> simp [z]
  apply lift.trans
  apply (MeasureTheory.measure_iUnion_le _).trans
  rw [tsum_fintype,PMF.toOuterMeasure_bind_apply,tsum_fintype,Finset.mul_sum]
  apply Finset.sum_le_sum;intro i _
  rw [Probability.PMF.uniformOfFintype_apply,Fintype.card_fin,←mul_assoc,ENNReal.mul_inv_cancel]
  · rw [one_mul,PMF.toOuterMeasure_map_apply]
  · exact_mod_cast Nat.ne_of_gt (by positivity : 0<2^k)
  · simp
end Foundations.FSOnlineBound
