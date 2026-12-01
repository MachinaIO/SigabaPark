import Definitions.Def_Foundations_MerkleVisitTable

open Foundations Foundations.MerkleVisitTable SigabaNeo Foundations.Cascade.RedLookup Foundations.GGMHM Foundations.MerkleSlotSimulation

theorem solution (Be slots B g : ℕ) (pool : ℕ → (List Bool) × (List Bool)) (pk : (List Bool)) (seen : Visits (List Bool)) (path v : List (List Bool))
    (visit : v∈IndexedSignatureTree.touched [] path)
    (cap : (rows pool pk g 0 (seen++IndexedSignatureTree.touched [] path)).length≤slots)
    (entries : ∀ e∈rows pool pk g 0 (seen++IndexedSignatureTree.touched [] path),EntOK Be e)
    (fit : (encodeTuple [encodeTuple v,tableWord (rows pool pk g 0 (seen++IndexedSignatureTree.touched [] path))]).length≤B) :
    let next:=seen++IndexedSignatureTree.touched [] path
    (lookupM Be slots B).run (encodeTuple [encodeTuple v,tableWord (rows pool pk g 0 next)])=
      PMF.pure (resultWord (some (if next.idxOf v = g then (true,pk) else
        (false,encodeTuple [(pool (next.idxOf v)).1,(pool (next.idxOf v)).2])))) := by
  exact Foundations.MerkleVisitTable.online Be slots B g pool pk seen path v visit cap entries fit
