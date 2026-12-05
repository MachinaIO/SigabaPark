import Definitions.Def_Foundations_BLSAggregateLoadRow
import Definitions.Def_Foundations_BLSAggregateRowSpace
/-! # Table, output-word and counter bounds through adaptive aggregate row extraction -/
namespace Foundations.BLSAggregateFoldSpace
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSAggregateClient BLSAggregateROM BLSArithmetic
open BLSAggregateAdaptiveFold BLSAggregateAccepted BLSAggregateWire Cascade.RedLookup
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params)
local instance : BEq (Idx P I) := instBEqOfDecidableEq
theorem loaded (Q t : ℕ) (pop : Bool) (pk : Key P) (r : Submitted P I) (st : BLSAggregateSample.Dict (I:=I) P)
    (y) (hy : y∈(load P (BLSBoundedReduction.entries P Q t) pop pk r st).support) :
    y.2.length ≤ st.length+3 := by
  simp only [load,loadRow,popSample,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,
    PMF.bind_bind,PMF.pure_bind,PMF.mem_support_bind_iff,PMF.support_pure,Set.mem_singleton_iff] at hy
  obtain ⟨a,ha,j,hj,rfl⟩ := hy
  exact (BLSAggregateLoadRow.growth P Q t _ _ _ hj).trans (Nat.succ_le_succ (BLSAggregateLoadRow.sample_growth P pop Q t _ _ st _ ha))
theorem step (T : Transfer P) (pop : Bool) (Q t : ℕ) (pk : Key P) (r : Submitted P I) (st y : State (I:=I) P)
    (hy : y∈(BLSAggregateAdaptiveFold.step P (BLSBoundedReduction.entries P Q t) pop pk T r st).support) :
    y.1.length ≤ st.1.length+3 ∧ y.2.2 ≤ st.2.2+1 ∧ y.2.1.length≤(CurveScalar.machine P.val.curve P.val.q.log2).bound := by
  obtain ⟨a,ha,h⟩ := (PMF.mem_support_bind_iff ..).mp hy
  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  exact ⟨loaded P Q t pop pk r st.1 a ha,by change st.2.2+(if select P a.1 then 1 else 0) ≤ st.2.2+1;split <;> omega,BLSAggregateRowSpace.point P T pop _ _ _ hv⟩
end Foundations.BLSAggregateFoldSpace
