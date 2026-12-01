import Definitions.Def_Foundations_HORSTChallengeOpenings

open Foundations Foundations.HORSTChallengeOpenings SigabaNeo Turing Foundations.MerkleTree
open Foundations.HORST (Index)
open Foundations.HORSTPathMachine (leaves)
open Foundations.HORSTManyPaths (n openings)

theorem Foundations.HORSTChallengeOpenings.planted_table_signing (q : Params) (k b : ℕ) (src key : W) (H : Machine) (ht : 0<q.digestLen)
    (f : W → W) (hf : ∀ v : W,v.length=2*q.digestLen → (f v).length=q.digestLen)
    (call : ∀ v : W,v.length=2*q.digestLen → H.run (encodeTuple [src,key,v])=PMF.pure (MultiTapeTM.frame (f v)))
    (t sk : Index q.depth → W) (widths : ∀ i,(t i).length=q.digestLen)
    (secret : ∀ i,(sk i).length=q.itemLen) (bits : W) (bl : bits.length=n q) :
    let xs:=leaves q.depth sk
    (core q k b key.length src H).run (encodeTuple [bits,key,encodeTuple xs,encodeTuple (leaves q.depth t)])=
      PMF.pure (encodeTuple [encodeTuple (GeneralLamport.Native.select bits (openings xs (proofs q f t)))]) := by
  sorry
