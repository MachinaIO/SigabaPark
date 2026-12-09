import Definitions.Def_Foundations_HORSTCollisionPort

open Foundations Foundations.HORSTCollisionPort SigabaNeo Foundations.MerkleTree Foundations.HORSTPathMachine
open Foundations.HORST (Index)

theorem solution (q : Params) (k : ℕ) (ht : 0<q.digestLen) (H : Impl CRHash.sig)
    (f : W → W → W) (hf : CompressesBy q k H f) (wd : CRHash.WellDefined (hParams q k) H)
    (key : W) (hk : key∈(CRHash.setup (hParams q k) H).support) (i : Index q.depth)
    (y x x' : W) (ss ss' : List W) (hy : y.length=q.digestLen)
    (hx : x.length=q.itemLen) (hx' : x'.length=q.itemLen) (ne : x≠x')
    (len : ss.length=q.depth) (len' : ss'.length=q.depth)
    (hs : ∀ s∈ss,s.length=q.digestLen) (hs' : ∀ s∈ss',s.length=q.digestLen)
    (ok : HORST.climb (node (f key)) q.depth i (f key x) ss=some y)
    (ok' : HORST.climb (node (f key)) q.depth i (f key x') ss'=some y) :
    ∃ u v : W,(MTP.postQP q k H).run (encodeTuple [input q i y x x' ss ss',key])=PMF.pure (encodeTuple [u,v]) ∧
      u≠v ∧ (u.length=q.itemLen ∨ u.length=2*q.digestLen) ∧
      (v.length=q.itemLen ∨ v.length=2*q.digestLen) ∧ f key u=f key v := by
  exact Foundations.HORSTCollisionPort.collision q k ht H f hf wd key hk i y x x' ss ss' hy hx hx' ne len len' hs hs' ok ok'
