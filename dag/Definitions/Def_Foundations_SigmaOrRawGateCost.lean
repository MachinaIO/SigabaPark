import Definitions.Def_Foundations_SigmaOrRawOpen
import Definitions.Def_Foundations_IDHostFields
namespace Foundations.SigmaOrRawGateCost
open SigabaNeo ShamirRoot MerkleBounds Yao.PrepWriter Cascade.PacketRoute
theorem finish {I : Type} {z n t : I → ℕ} (a : Poly z n) (b : Poly z t) :
    Poly z (fun i => (SigmaOrRawOpen.stage (n i) (t i)).bound) := by
  have wd : ∀ N T,(SigmaOrRawOpen.dispatch N T).bound≤200*(N+T+2) := by
    intro N T; cases T <;> simp [SigmaOrRawOpen.dispatch,SigmaOrRawOpen.noReply,SigmaOrRawOpen.live,
      tuple,framed,cat,lit,test,field,slice] <;> omega
  have wdP : Poly z (fun i => (SigmaOrRawOpen.dispatch (n i) (t i)).bound) :=
    ((MerkleBounds.const 200).mul ((a.add b).add (MerkleBounds.const 2))).of_le (fun i => wd (n i) (t i))
  simp only [SigmaOrRawOpen.stage,route,List.length_cons,List.length_nil]
  repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
end Foundations.SigmaOrRawGateCost
