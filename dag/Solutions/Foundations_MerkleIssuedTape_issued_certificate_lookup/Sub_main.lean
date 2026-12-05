import Definitions.Def_Foundations_MerkleIssuedTape

open Foundations Foundations.MerkleIssuedTape SigabaNeo Foundations.IndexedSignatureTree Foundations.Cascade.RedLookup Foundations.GGM Foundations.GGMHM

theorem solution (Be n B : ℕ) (pk : Node W → W) (log : List (Node W × W)) (v : Node W) (i w : W)
    (hc : (table (rows pk log)).length≤n) (he : ∀ e∈table (rows pk log),EntOK Be e)
    (hB : (encodeTuple [addr (v,i,w),tableWord (table (rows pk log))]).length≤B) :
    (lookupM Be n B).run (encodeTuple [addr (v,i,w),tableWord (table (rows pk log))]) =
      PMF.pure (resultWord (if (v,i,w)∈rows pk log then some (true,[]) else none)) := by
  exact Foundations.MerkleIssuedTape.issuedLookup Be n B pk log v i w hc he hB
