import Definitions.Def_Foundations_SigmaOrRawIndex

namespace Foundations.SigmaOrRawPairCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib MerkleBounds ShamirRoot GGMHM ElGamalM GlueP
open Yao.PrepWriter Cascade.PacketRoute
theorem pair {I : Type} {z n : I → ℕ} {f g : I → Stage} (hn : Poly z n)
    (hf : Poly z (fun i => (f i).bound)) (hg : Poly z (fun i => (g i).bound)) :
    Poly z (fun i => (IDHostPacket.pair (n i) (f i) (g i)).bound) := by
  have L : Poly z (fun i => IDHostPacket.span (n i) (f i) (g i)) :=
    (MerkleBounds.const 10).mul (((hn.add hf).add hg).add (MerkleBounds.const 1))
  simp only [IDHostPacket.pair,ShamirRoot.seq,first,IDHostPacket.dup,IDHostPacket.dupP,pcount,pcount_frmL,
    IDHostPacket.swap,route,tuple,cat,framed,lit,field,slice,Carry.onFirstFactor,List.length_cons,List.length_nil]
  repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
open SigmaOrRawIndex
theorem prep : Poly SigmaOrRawIndex.size (fun i => (SigmaOrRawIndex.first i).bound) := by
  have n : Poly SigmaOrRawIndex.size Args.N := linear (by intro i;unfold SigmaOrRawIndex.size;omega)
  have t : Poly SigmaOrRawIndex.size Args.T := linear (by intro i;unfold SigmaOrRawIndex.size;omega)
  have b := bank.cost
  have cnt : Poly SigmaOrRawIndex.size (fun i => (SigmaOrRawCount.code (bank.gate i).bound i.T).pcount) :=
    ((MerkleBounds.const 1).add (t.mul (((MerkleBounds.const 10).mul (b.add (MerkleBounds.const 1))).add (MerkleBounds.const 10)))).of_le (fun _ => SigmaOrRawCount.count ..)
  have stage : Poly SigmaOrRawIndex.size (fun i => (SigmaOrRawCount.stage (bank.gate i).bound i.T).bound) := by
    simp only [SigmaOrRawCount.stage]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have ix : Poly SigmaOrRawIndex.size (fun i => (index i).bound) := ((MerkleBounds.const 500000).mul b).mul stage
  exact pair n request.cost (pair n ix state.cost)
end Foundations.SigmaOrRawPairCost
