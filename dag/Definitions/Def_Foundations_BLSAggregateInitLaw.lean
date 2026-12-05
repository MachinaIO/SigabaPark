import Definitions.Def_Foundations_BLSAggregateDriverLemmas
namespace Foundations.BLSClosedAggregate
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateROM BLSAggregateClient
open BLSAggregateHost (ops read count dict cap packet physical)
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
theorem sampledStart (pop : Bool) (Q t : ℕ) (pk : Key P) (a : Scalar P) :
    ProbOracleComp.runWith (memoize (fun _ : Idx P I => BLSBoundedReduction.entries P Q t)) (start P pop pk (point P a.val)) [] =
    ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t) (start P pop pk (point P a.val)) [] := by
  let eval (e : BEq (Idx P I)) := ProbOracleComp.runWith (@memoize (Idx P I) (Entry P) PMF _ e
    (fun _ => BLSBoundedReduction.entries P Q t)) (start P pop pk (point P a.val)) []
  exact congrArg eval (lawful_eq (inferInstance : BEq (Idx P I)) instBEqOfDecidableEq)
end Foundations.BLSClosedAggregate
