import Definitions.Def_Foundations_BLSAggregateFoldCost
import Definitions.Def_Foundations_BLSAggregateUnframeCost
namespace Foundations.BLSAggregatePostCost
open SigabaNeo Cslib ROM Pairing BLSArithmetic BLSRecognition ShamirRoot MerkleBounds Cascade.PacketRoute Cascade.PacketChain BLSRouteCost
open BLSAggregateFoldCostBase
noncomputable def stage (i : Args) (pop : Bool) (b : ℕ) :=
  BLSAggregatePost.prepareInput i.p (chain (BLSVerifyMachine.evaluator (BLSAggregateFoldCost.repeated i pop))
    (BLSAggregatePost.recoverStage i.p i.M)) b
theorem controlled (pop : Bool) : C (fun i => stage i pop) := by
  have loop : C (fun i _ => BLSVerifyMachine.evaluator (BLSAggregateFoldCost.repeated i pop)) :=
    fun _ _ => BLSAggregateFoldCost.cost pop
  have fold : C (fun i _ => chain (BLSVerifyMachine.evaluator (BLSAggregateFoldCost.repeated i pop)) (BLSAggregatePost.recoverStage i.p i.M)) :=
    chainP loop BLSAggregateUnframeCost.unframe
  exact chainP BLSRouteCost.openState (chainP BLSAggregatePost.openOut_bound (chainP BLSAggregateUnframeCost.ready fold))
theorem uniform : ∃ k d : ℕ, ∀ {I : Type} (G : Certified.Params) (c : I ↪ Word)
    (K : Subgroup G) (R : Message c) (T : Transfer G) (pop : Bool) (Q t L N V M B : ℕ),
    (BLSAggregatePost.machine G c K R T pop Q t L N V M B).M.cost ≤
    k*(size ⟨⟨⟨G,Q,t,L⟩,N,B,_,_,R,K⟩,T,V,M⟩ + 1)^d := by
  have b : P (fun i => i.B) := linear (by intro i;unfold size BLSAggregateReplyCost.size;omega)
  have each (pop : Bool) := (controlled pop _ b).of_le (fun i => (stage i pop i.B).cost)
  obtain ⟨k,d,h⟩ := (each false).add (each true)
  refine ⟨k,d,?_⟩
  intro I G c K R T pop Q t L N V M B
  let i : Args := ⟨⟨⟨G,Q,t,L⟩,N,B,_,_,R,K⟩,T,V,M⟩
  cases pop
  · exact (Nat.le_add_right ..).trans (h i)
  · exact (Nat.le_add_left ..).trans (h i)
end Foundations.BLSAggregatePostCost
