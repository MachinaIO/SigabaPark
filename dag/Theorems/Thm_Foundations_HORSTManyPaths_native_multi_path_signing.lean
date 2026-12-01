import Definitions.Def_Foundations_HORSTManyPaths

open Foundations Foundations.HORSTManyPaths SigabaNeo Foundations.MerkleTree

theorem Foundations.HORSTManyPaths.native_multi_path_signing (q : Params) (k b K V : ℕ) (ht : 0<q.digestLen) (H : Impl CRHash.sig)
    (f : W → W → W) (hf : CompressesBy q k H f) (wd : CRHash.WellDefined (hParams q k) H)
    (key : W) (hk : key∈(CRHash.setup (hParams q k) H).support) (keyLen : key.length=K)
    (xs : List W) (dataset : ADS.IsDataSet (adsParams q b) xs)
    (m bits : W) (E : Machine) (enc : E.run m=PMF.pure bits) (ml : m.length≤V) (bl : bits.length=n q) :
    let ps := (List.range xs.length).map fun j => encodeTuple (MerkleTree.path (f key) q.depth xs j)
    (signer q k b K V H E).run (encodeTuple (m::key::xs))=
      PMF.pure (encodeTuple [encodeTuple (GeneralLamport.Native.select bits (openings xs ps))]) := by
  sorry
