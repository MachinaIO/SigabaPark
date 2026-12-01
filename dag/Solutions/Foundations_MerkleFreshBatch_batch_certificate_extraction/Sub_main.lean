import Definitions.Def_Foundations_MerkleFreshBatch

open Foundations Foundations.MerkleFreshBatch SigabaNeo Foundations.GGMHM Foundations.Cascade.RedLookup
open Foundations.MerkleIssuedTape (W table)

theorem solution (Be n B L F : ℕ) (rs : List Edge) (xs : Path) (f : W)
    (hc : rs.length≤n) (he : ∀ e∈table rs,EntOK Be e)
    (query : ∀ z∈xs,(req (table rs) z).length≤B)
    (fit : ∀ z∈xs,z.2.length≤L ∧ (answer rs z).length≤L)
    (ha : (encodeTuple (payloads xs)).length≤L) (hf : f.length≤L)
    (hr : (encodeTuple (xs.map (answer rs))).length≤L)
    (t : (lookupM Be n B).time≤F) (budget : ∀ v∈calls rs xs++[encodeTuple (payloads xs),f],v.length≤F) :
    (machine Be n B L F xs.length).run (encodeTuple (calls rs xs++[encodeTuple (payloads xs),f])) =
      PMF.pure (MerkleFreshEdge.select f (data rs xs)) := by
  exact Foundations.MerkleFreshBatch.run Be n B L F rs xs f hc he query fit ha hf hr t budget
