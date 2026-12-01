import Definitions.Def_Foundations_BLSAggregateDriverProof
namespace Foundations.BLSClosedAggregate
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateROM BLSAggregateClient
open BLSAggregateHost (ops read count dict cap packet physical)
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
theorem extendBound {x c : ℝ} (u v : PMF Bool) (h : x≤c*(u true).toReal)
    (m : u true≤v true) (hc : 0≤c) : x≤c*(v true).toReal :=
  h.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (PMF.apply_ne_top v true) m) hc)

attribute [local irreducible] BLSClosedAggregate.success BLSAggregateBounded.success BLSAggregateROM.experiment
  BLSBoundedReduction.precision
theorem security (pop : Bool) (Q L M : ℕ) (A : Machine (ops pop)) (bound : ∀ i,(code i).length≤L) (hq : M<P.val.q) :
    prob (experiment P code pop Q M A) (BLSMarking.eligible Q) ≤
      2.721*((Q:ℝ)+1)*((success P code K R T pop Q (BLSBoundedReduction.precision (A.time*2+3*M)) L M A) true).toReal := by
  let t := BLSBoundedReduction.precision (A.time*2+3*M)
  let u := BLSAggregateBounded.success P code pop Q M t T A
  let v := BLSClosedAggregate.success P code K R T pop Q t L M A
  let c : ℝ := 2.721*((Q:ℝ)+1)
  let x := prob (BLSAggregateROM.experiment P code pop Q M A) (BLSMarking.eligible Q)
  have hx : x≤c*(u true).toReal := BLSAggregateBounded.finite P code pop Q M T hq A
  have hv : u true≤v true := BLSClosedAggregate.challenger P code K R T pop Q t L M A bound hq
  have hc : 0≤c := by dsimp only [c];positivity
  exact extendBound (x:=x) (c:=c) u v hx hv hc
end Foundations.BLSClosedAggregate
