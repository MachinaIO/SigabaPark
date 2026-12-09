import Definitions.Def_Foundations_BLSAggregateSample
/-! # Table, output-word and counter bounds through adaptive aggregate row extraction -/
namespace Foundations.BLSAggregateTableSpace
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSAggregateClient BLSAggregateROM BLSArithmetic
open Cascade.RedLookup
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params)
local instance : BEq (Idx P I) := instBEqOfDecidableEq
theorem table (code : I ↪ Word) (L V : ℕ) (s : BLSAggregateSample.Dict (I:=I) P)
    (len : ∀ i,(code i).length≤L) (hs : s.length≤V) :
    (BLSAggregateSample.table P code s).length≤V*(2*BLSRecognizedLookup.entryBound P (BLSAggregateIndex.width P L)+1) := by
  let f := BLSAggregateSample.tag P code
  have H := length_tableWord (BLSRecognizedLookup.entryBound P (BLSAggregateIndex.width P L))
    (BLSCacheMachine.repr f (BLSPrivateLookup.wire P) s) (by
      intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact BLSRecognizedLookup.fitEntry P _ _ _ (BLSAggregateIndex.length P code L len y.1))
  have eq : (BLSCacheMachine.repr f (BLSPrivateLookup.wire P) s).length=s.length := by simp [BLSCacheMachine.repr]
  rw [eq] at H
  exact H.trans (Nat.mul_le_mul_right _ hs)
end Foundations.BLSAggregateTableSpace
