import Definitions.Def_Foundations_BLSAggregatePublic
import Definitions.Def_Foundations_BLSAggregateLoadRow
/-! # Adaptive aggregate public table capacity under the forger's clock -/
namespace Foundations.BLSAggregatePublicSpace
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSAggregateROM BLSArithmetic BLSAggregateClient
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params)
local instance : BEq (Idx P I) := instBEqOfDecidableEq
theorem growth {α : Type} (Q t : ℕ) (C : Client (I:=I) P α) (n : ℕ) (h : C.IsQueryBounded n)
    (st : BLSAggregateSample.Dict (I:=I) P) (z : α × BLSAggregateSample.Dict (I:=I) P)
    (hz : z∈(ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t) C st).support) : z.2.length ≤ st.length+n := by
  unfold ProbOracleComp.runWith OracleComp.runWith at hz
  induction h generalizing st z with
  | pure x n =>
    rw [OracleComp.run_interpret_pure] at hz
    change z∈(PMF.pure (x,st)).support at hz
    rw [PMF.mem_support_pure_iff] at hz
    subst z;exact Nat.le_add_right .. 
  | liftBind i c n hf ih =>
    simp only [OracleComp.run_interpret_bind,OracleComp.run_interpret_query,Probability.PMF.monad_bind_eq_bind,
      PMF.mem_support_bind_iff] at hz
    obtain ⟨y,hy,hz⟩ := hz
    have H := ih y.1 y.2 z hz
    cases i with
    | inl u =>
      simp only [OracleComp.sumHandler,Sum.elim_inl,StateT.lift] at hy
      obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      exact H
    | inr k =>
      have ht := BLSAggregateLoadRow.growth P Q t k st y hy
      change z.2.length ≤ st.length+(n+1)
      omega
theorem port (code : I ↪ Word) (pop : Bool) (Q t : ℕ) (pk : Key P) (a b : Scalar P)
    (o : Fin (if pop then 3 else 2) × Word) (s : BLSAggregatePublic.S (I:=I) P) (z)
    (hz : z∈(BLSAggregatePublic.oracle P code pop Q t pk a b o s).support) : z.2.2.length ≤ s.2.length+2 := by
  rcases (PMF.mem_support_map_iff ..).mp hz with ⟨x,hx,rfl⟩
  exact growth P Q t _ 2 (BLSAggregateClient.port_calls P code pop Q pk _ _ o s.1) s.2 x hx
end Foundations.BLSAggregatePublicSpace
