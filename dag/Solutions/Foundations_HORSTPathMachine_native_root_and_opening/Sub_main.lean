import Definitions.Def_Foundations_HORSTPathMachine

open Foundations Foundations.HORSTPathMachine SigabaNeo Foundations.HORST Foundations.MerkleTree

theorem solution (q : MerkleTree.Params) (k b : ℕ) (ht : 0<q.digestLen) (H : Impl CRHash.sig)
    (f : W → W → W) (hf : CompressesBy q k H f) (wd : CRHash.WellDefined (hParams q k) H)
    (key : W) (hk : key∈(CRHash.setup (hParams q k) H).support)
    (t : Index q.depth → W) (width : ∀ i,(t i).length=q.itemLen) (i : Index q.depth) :
    let T := leaves q.depth t
    let j := slot q.depth i
    let M := MTU.implementation q k b H
    ADS.hash (adsParams q b) M key T=PMF.pure (tree (node (f key)) q.depth (f key ∘ t)) ∧
    ADS.prove (adsParams q b) M key (j+1) (T.getD j []) T=
      PMF.pure (encodeTuple (siblings (node (f key)) q.depth (f key ∘ t) i).reverse) := by
  exact Foundations.HORSTPathMachine.native q k b ht H f hf wd key hk t width i
