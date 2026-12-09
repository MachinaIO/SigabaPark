import Definitions.Def_Foundations_BLSAggregateInstanceBound
namespace Foundations.BLSClosedAggregate
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateROM BLSAggregateClient
open BLSAggregateHost (ops read count dict cap packet physical)
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
open Classical in
noncomputable def success (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)) : PMF Bool :=
  (coCDHLaw P.val).bind fun (w,S) => ((machine P code K R T pop Q t L M A).run w).map fun v => decide (v∈S)
set_option maxHeartbeats 500000 in
theorem challenger (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)) (bound : ∀ i,(code i).length≤L) (hq : M<P.val.q) :
    BLSAggregateBounded.success P code pop Q M t T A true ≤ success P code K R T pop Q t L M A true := by
  classical
  unfold BLSAggregateBounded.success success coCDHLaw
  simp only [BLSReference.scalar_law,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,PMF.bind_bind,PMF.pure_bind,PMF.bind_map,Function.comp_def]
  have mono {α : Type} (D : PMF α) (f g : α → PMF Bool) (h : ∀ i,f i true≤g i true) : D.bind f true≤D.bind g true := by
    simp only [PMF.bind_apply];exact tsum_le_tsum fun u => mul_le_mul_right (h u) _
  apply mono (BLSGroupROM.uniformScalar P);intro a;apply mono (BLSGroupROM.uniformScalar P);intro b
  rw [rawInput P code T pop Q t M A a b]
  apply instance_bound P code K R T pop Q t L M A bound hq a b
  simp only [Set.mem_singleton_iff]
  intro h
  have len : (P.val.g1 (a.val*b.val%P.val.q)).length=BLSSingleCapacity.n P := CurvePoint.point_len ..
  rw [←h] at len
  simp [BLSSingleCapacity.n] at len

end Foundations.BLSClosedAggregate
