import Definitions.Def_Foundations_BLSAggregateReplyCost
import Definitions.Def_Foundations_BLSArithmetic
/-! # Cost of adaptive table reads, correction, and multiplicity update -/
namespace Foundations.BLSAggregateFoldCostBase
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Pairing BLSArithmetic ShamirRoot MerkleBounds
open Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter BLSRouteCost
structure Args extends toReply : BLSAggregateReplyCost.Args where
  transfer : Transfer p
  V : ℕ
  M : ℕ
noncomputable def size (i : Args) := BLSAggregateReplyCost.size i.toReply+i.transfer.machine.cost+
  AdditivePad.width i.p.val.q+i.V+i.M
abbrev P := Poly size
abbrev C := Controlled size
def base (i : Args) (b : ℕ) : BLSAggregateReplyCost.Args := {i.toReply with B := b}
theorem lift {f : BLSAggregateReplyCost.Args → ℕ → Stage} (h : BLSAggregateReplyCost.C f) :
    C (fun i b => f (base i b) b) := by
  intro b hb
  have H := h BLSAggregateReplyCost.Args.B (linear (by intro i;unfold BLSAggregateReplyCost.size;omega))
  obtain ⟨K,d,H⟩ := H
  have sz : P (fun i => BLSAggregateReplyCost.size (base i (b i))) :=
    ((linear (f:=size) (by intro;omega)).add hb).of_le fun i => by
    change BLSAggregateSetupCost.size i.toArgs + i.N + b i + i.k.machine.cost + i.r.machine.cost ≤ size i + b i
    unfold size BLSAggregateReplyCost.size
    omega
  exact ((const K).mul ((sz.add (const 1)).pow d)).of_le (fun i => H (base i (b i)))
end Foundations.BLSAggregateFoldCostBase
