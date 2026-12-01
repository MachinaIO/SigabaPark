import Definitions.Def_Foundations_HORSTPublicTree

open Foundations Foundations.HORSTPublicTree SigabaNeo Turing
open Foundations.MerkleTree (adsPw)
open Foundations.HORST (Index tree siblings)
open Foundations.HORSTPathMachine (node leaves slot)

theorem solution (q : MerkleTree.Params) (k b : ℕ) (src key : W) (H : Machine) (ht : 0<q.digestLen)
    (f : W → W) (hf : ∀ v : W,v.length=2*q.digestLen → (f v).length=q.digestLen)
    (call : ∀ z : W,z.length=2*q.digestLen → H.run (encodeTuple [src,key,z])=PMF.pure (MultiTapeTM.frame (f z)))
    (ys : Index q.depth → W) (width : ∀ j,(ys j).length=q.digestLen) (i : Index q.depth) :
    let T:=leaves q.depth ys
    let pw:=adsPw (params q) b
    (rootM q k b key.length src H).run (encodeTuple [pw,key,encodeTuple T])=
        PMF.pure (encodeTuple [tree (node f) q.depth ys]) ∧
      (pathM q k b key.length src H).run (encodeTuple [pw,key,unary (slot q.depth i+1),[],encodeTuple T])=
        PMF.pure (encodeTuple [encodeTuple (siblings (node f) q.depth ys i).reverse]) := by
  exact Foundations.HORSTPublicTree.publicPaths q k b src key H ht f hf call ys width i
