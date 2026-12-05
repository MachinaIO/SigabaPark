import Definitions.Def_Foundations_BLSAggregatePost
namespace Foundations.BLSAggregatePost
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateROM BLSAggregateClient
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter
open BLSAggregateSetup (view state)
open BLSAggregateParsedRows (Raw)

variable (P : Certified.Params)
variable {I : Type} [Fintype I] [DecidableEq I] (code : I ↪ W)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
local instance : BEq (Idx P I) := instBEqOfDecidableEq
set_option maxHeartbeats 500000 in
theorem accepted (pop : Bool) (Q t L N V M B : ℕ) (pk : Key P) (x u v tok w sig : W)
    (st : BLSAggregateSample.Dict (I:=I) P) (ss : List (BLSAggregateAccepted.Submitted P I))
    (len : ∀ i,(code i).length≤L) (hq : M<P.val.q) (hn : st.length+3*M≤N)
    (hw : w.length≤V) (hraw : parsed P code pop M w=some (ss,sig))
    (h : (encodeTuple [w,state x pk.val u v tok (BLSAggregateSample.table P code st)]).length≤B) :
    (machine P code K R T pop Q t L N V M B).M.run (encodeTuple [w,state x pk.val u v tok (BLSAggregateSample.table P code st)]) =
      BLSAggregateAdaptiveFold.finish P (BLSBoundedReduction.entries P Q t) pop pk T code M w st := by
  obtain ⟨rs,eq,he,hm,hgood⟩ := BLSAggregateParsedRows.accepted P code pop M w sig ss hraw
  subst ss
  subst w
  let z : BLSAggregateAdaptiveFold.State (I:=I) P := (st,BLSAggregateWire.group P 0,0)
  have ks := (field_len _ _ (show encodeTuple (rs.map Raw.kw)∈[encodeTuple (rs.map Raw.kw),encodeTuple (rs.map Raw.mw),sig] by simp)).trans hw
  have ms := (field_len _ _ (show encodeTuple (rs.map Raw.mw)∈[encodeTuple (rs.map Raw.kw),encodeTuple (rs.map Raw.mw),sig] by simp)).trans hw
  have hs := (field_len _ sig (by simp : sig∈[encodeTuple (rs.map Raw.kw),encodeTuple (rs.map Raw.mw),sig])).trans hw
  have zg : BLSAggregateWire.group P 0 = P.val.g1 0 := by simp [BLSAggregateWire.group]
  have zeroFit : (BLSAggregateWire.group P 0).length ≤ BLSAggregateFoldMachine.U P := by
    rw [zg]
    exact (CurvePoint.point_len P.val.curve (P.val.curve.smul 0 P.val.curve.gen)).le.trans (Nat.le_add_left ..)
  have valid : BLSAggregateFoldMachine.Valid P code pop N V M M (rs,z) :=
    ⟨hm,hgood,ks,ms,hn,by simp [z],zeroFit⟩
  unfold BLSAggregateAdaptiveFold.finish
  rw [hraw]
  simp only [zg]
  let F := foldStage P code K R T pop Q t L N V M
  have hf := foldLaw P code K R T pop Q t L N V M pk sig rs z len hs valid (by simpa [z] using hm) hq
  simp only [BLSAggregateFoldMachine.enc,BLSAggregateRound.enc,z,zg,BLSAggregateCountRow.tokens,List.replicate_zero] at hf
  exact (prefixLaw P F B _ _ sig x pk.val u v tok _ h).trans hf
end Foundations.BLSAggregatePost
