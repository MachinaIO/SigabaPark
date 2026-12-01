import Definitions.Def_Foundations_HORSTForgeryDriver

open Foundations Foundations.HORSTForgeryDriver SigabaNeo Turing Foundations.MerkleTree
open Foundations.HORST (Index)
open Foundations.HORSTPathMachine (leaves node)
open Foundations.HORSTManyPaths (n openings)
open Foundations.HORSTChallengeOpenings (W proofs)

theorem solution (B : ℕ) (q : Params) (k b : ℕ) (src key : W) (H E Ask Forge : Machine) (ht : 0<q.digestLen)
    (f : W → W) (hf : ∀ v : W,v.length=2*q.digestLen → (f v).length=q.digestLen)
    (call : ∀ v : W,v.length=2*q.digestLen → H.run (encodeTuple [src,key,v])=PMF.pure (MultiTapeTM.frame (f v)))
    (t sk : Index q.depth → W) (widths : ∀ i,(t i).length=q.digestLen)
    (secret : ∀ i,(sk i).length=q.itemLen) (mask : W → W)
    (encode : ∀ m∈(Ask.run (HORST.tree (node f) q.depth t)).support,E.run m=PMF.pure (mask m) ∧ (mask m).length=n q)
    (budget : ∀ v∈[HORST.tree (node f) q.depth t,key,encodeTuple (leaves q.depth sk),encodeTuple (leaves q.depth t)],v.length≤B)
    (time : Ask.time≤B) :
    let root:=HORST.tree (node f) q.depth t
    let xs:=leaves q.depth sk
    (driver B q k b key.length src H E Ask Forge).run (encodeTuple [root,key,encodeTuple xs,encodeTuple (leaves q.depth t)])=
      (Ask.run root).bind fun m =>
        Forge.run (encodeTuple [encodeTuple [encodeTuple (GeneralLamport.Native.select (mask m) (openings xs (proofs q f t)))],root,m]) := by
  exact Foundations.HORSTForgeryDriver.forging B q k b src key H E Ask Forge ht f hf call t sk widths secret mask encode budget time
