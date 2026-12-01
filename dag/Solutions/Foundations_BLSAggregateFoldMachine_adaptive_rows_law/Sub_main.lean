import Definitions.Def_Foundations_BLSAggregateFoldMachine

open Foundations SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateROM BLSAggregateClient BLSAggregateFoldMachine
open BLSAggregateParsedRows (Raw)
local instance {I : Type} [DecidableEq I] (P : Certified.Params) : BEq (Idx P I) := instBEqOfDecidableEq

theorem solution {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word) (K : Subgroup P) (R : Message code) (T : Transfer P) (pop : Bool) (Q t L N V M : ℕ)
    (pk : Key P) (sig : Word) (rs : List (Raw P I)) (z : State (I:=I) P) (len : ∀ i,(code i).length≤L)
    (hs : sig.length≤V) (h : Valid P code pop N V M M (rs,z)) :
    (machine P code K R T pop Q t L N V M).run (BLSAggregateRepeat.wrap (enc P code pk sig (rs,z))) =
      (BLSAggregateAdaptiveFold.fold P (BLSBoundedReduction.entries P Q t) pop pk T (rs.map Raw.row) z).map
        (fun s => BLSAggregateRepeat.wrap (enc P code pk sig ([],s))) := by
  exact BLSAggregateFoldMachine.run P code K R T pop Q t L N V M pk sig rs z len hs h
