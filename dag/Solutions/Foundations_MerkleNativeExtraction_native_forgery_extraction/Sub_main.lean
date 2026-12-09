import Definitions.Def_Foundations_MerkleNativeExtraction

open Foundations Foundations.MerkleNativeExtraction SigabaNeo Foundations.IndexedSignatureTree Foundations.MerkleTreePlantedNode Foundations.MerkleFreshBatch
open Foundations.MerkleIssuedTape (W rows table)

theorem solution (Be n B L F : ℕ) (pk : Node W → W) (log : List (Node W × W))
    (m : W) (p : List W) (cs : List (W × W)) (last : Option W) :
    let rs:=rows pk log
    let a:=plan m [] p cs last
    rs.length≤n → (∀ e∈table rs,GGMHM.EntOK Be e) →
    (∀ z∈a.1,(req (table rs) z).length≤B) →
    (∀ z∈a.1,z.2.length≤L ∧ (answer rs z).length≤L) →
    (encodeTuple (payloads a.1)).length≤L → a.2.length≤L →
    (encodeTuple (a.1.map (answer rs))).length≤L → (Cascade.RedLookup.lookupM Be n B).time≤F →
    (∀ v∈calls rs a.1++[encodeTuple (payloads a.1),a.2],v.length≤F) →
    (machine Be n B L F a.1.length).run (encodeTuple (calls rs a.1++[encodeTuple (payloads a.1),a.2])) =
      PMF.pure (enc (findEdge (fun u => (pk u,())) id log m [] p cs last)) := by
  exact Foundations.MerkleNativeExtraction.execution Be n B L F pk log m p cs last
