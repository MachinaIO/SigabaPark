import Definitions.Def_Foundations_BLSAggregateInitLaw
namespace Foundations.BLSClosedAggregate
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateROM BLSAggregateClient
open BLSAggregateHost (ops read count dict cap packet physical)
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
noncomputable def startLaw (pop : Bool) (Q t : ℕ) (a : Scalar P) :=
  ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t) (start P pop (key P a) (point P a.val)) []
noncomputable def referenceTail (pop : Bool) (Q t M : ℕ) (A : Machine (ops pop)) (a b : Scalar P)
    (v : Word × BLSAggregateSample.Dict (I:=I) P) :=
  (A.runWith (BLSAggregatePublic.oracle P code pop Q t (key P a) a b) v.1 ([],v.2)).bind (fun o =>
    (ProbOracleComp.runWith (memoize (fun _ : Idx P I => BLSBoundedReduction.entries P Q t)) (last P code pop M (key P a) o.1) o.2.2).bind (fun r => output P pop T r.1))
theorem gameLaw (pop : Bool) (Q t M : ℕ) (A : Machine (ops pop)) (a b : Scalar P) :
    BLSAggregateOnline.solve P code (BLSBoundedReduction.entries P Q t) pop Q M (key P a) (point P a.val) (point P b.val) A T =
    (startLaw (I:=I) P pop Q t a).bind (referenceTail P code T pop Q t M A a b) := by
  rw [BLSSharedHost.aggregate_law P code (BLSBoundedReduction.entries P Q t) pop Q M (key P a) (point P a.val) (point P b.val) A T]
  unfold BLSSharedHost.aggregate
  dsimp only
  rw [sampledStart (I:=I) P pop Q t (key P a) a,publicStep P code pop Q t (key P a) a b]
  rfl
end Foundations.BLSClosedAggregate
