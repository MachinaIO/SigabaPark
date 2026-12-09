import Definitions.Def_Foundations_HORSTVerifyMachine

open Foundations Foundations.HORSTVerifyMachine SigabaNeo Foundations.HORSTPathMachine Foundations.MerkleTree
open Foundations.HORST (Index)

theorem solution (q : MerkleTree.Params) (k b : ℕ) (ht : 0<q.digestLen) (H : Impl CRHash.sig)
    (f : W → W → W) (hf : CompressesBy q k H f) (wd : CRHash.WellDefined (hParams q k) H)
    (key : W) (hk : key∈(CRHash.setup (hParams q k) H).support) (i : Index q.depth)
    (x y : W) (ss : List W) (len : ss.length=q.depth) (hx : x.length=q.itemLen) (hy : y.length=q.digestLen)
    (hs : ∀ s∈ss,s.length=q.digestLen) :
    ADS.verify (adsParams q b) (MTU.implementation q k b H) key (unary (slot q.depth i+1))
      x y (encodeTuple ss.reverse)=PMF.pure (decide (HORST.climb (node (f key)) q.depth i (f key x) ss=some y)) := by
  exact Foundations.HORSTVerifyMachine.native q k b ht H f hf wd key hk i x y ss len hx hy hs
