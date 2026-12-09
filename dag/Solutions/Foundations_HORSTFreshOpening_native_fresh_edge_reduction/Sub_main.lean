import Definitions.Def_Foundations_HORSTFreshOpening

open Foundations Foundations.HORSTFreshOpening SigabaNeo Foundations.MerkleTree Foundations.HORSTPathMachine
open Foundations.HORST (Index)

theorem solution (q : Params) (k : ℕ) (ht : 0<q.digestLen) (H : Impl CRHash.sig)
    (f : W → W → W) (hf : CompressesBy q k H f) (wd : CRHash.WellDefined (hParams q k) H)
    (key : W) (hk : key∈(CRHash.setup (hParams q k) H).support)
    (secret : Index q.depth → W) (width : ∀ i,(secret i).length=q.itemLen)
    (signed forged : Finset (Index q.depth)) (neq : forged≠signed) (weight : signed.card≤forged.card)
    (alleged : (i : forged) → W × List W)
    (accepted : ∀ i : forged,HORST.climb (node (f key)) q.depth i (f key (alleged i).1) (alleged i).2 =
      some (HORST.tree (node (f key)) q.depth (f key ∘ secret)))
    (shape : ∀ i,(alleged i).1.length=q.itemLen ∧ (alleged i).2.length=q.depth ∧ ∀ z∈(alleged i).2,z.length=q.digestLen) :
    ∃ i : forged,(i:Index q.depth)∉signed ∧
      (f key (alleged i).1=f key (secret i) ∨
       ∃ u v : W,(MTP.postQP q k H).run (encodeTuple [HORSTCollisionPort.input q i
         (HORST.tree (node (f key)) q.depth (f key ∘ secret)) (alleged i).1 (secret i)
         (alleged i).2 (HORST.siblings (node (f key)) q.depth (f key ∘ secret) i),key])=PMF.pure (encodeTuple [u,v]) ∧
         u≠v ∧ (u.length=q.itemLen ∨ u.length=2*q.digestLen) ∧
         (v.length=q.itemLen ∨ v.length=2*q.digestLen) ∧ f key u=f key v) := by
  exact Foundations.HORSTFreshOpening.split q k ht H f hf wd key hk secret width signed forged neq weight alleged accepted shape
