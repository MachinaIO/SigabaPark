import Definitions.Def_Foundations_BLSAggregateGuardedBound
import Definitions.Def_Foundations_BLSAggregateNativeLaw
namespace Foundations.BLSClosedAggregate
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateROM BLSAggregateClient
open BLSAggregateHost (ops read count dict cap packet physical)
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
set_option maxHeartbeats 400000 in
theorem instance_bound (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)) (bound : ∀ i,(code i).length≤L)
    (hq : M<P.val.q) (a b : Scalar P) (S : Set Word) (reject : []∉S) :
    accepted (BLSAggregateOnline.solve P code (BLSBoundedReduction.entries P Q t) pop Q M (key P a)
      (point P a.val) (point P b.val) A T) S ≤
      accepted ((machine P code K R T pop Q t L M A).run (P.val.g1 a.val++P.val.g2 a.val++P.val.g1 b.val)) S := by
  rw [gameLaw P code T pop Q t M A a b,nativeLaw P code K R T pop Q t L M A a b bound]
  apply bind_le (startLaw (I:=I) P pop Q t a)
  intro v hv
  have H := BLSAggregateHost.initial P pop Q t (key P a) a v hv
  have initial : BLSAggregateHost.inv P A.time (A.time,[],v.2) := ⟨le_rfl,by have := H.2;change 2*A.time+v.2.length≤2*A.time+1;omega⟩
  exact guardedBound P code K R T pop Q t L M A bound hq (key P a) a b v.1 v.2 H.1 initial S reject
end Foundations.BLSClosedAggregate
