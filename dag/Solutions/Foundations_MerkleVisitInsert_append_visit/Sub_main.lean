import Definitions.Def_Foundations_MerkleVisitInsert

open Foundations Foundations.MerkleVisitInsert SigabaNeo Foundations.TDFExchange Foundations.MerkleVisitTable Foundations.Cascade.RedLookup

theorem solution (B g : ℕ) (pool : ℕ → (List Bool) × (List Bool)) (pk : (List Bool)) (seen : MerkleSlotSimulation.Visits (List Bool)) (v : List (List Bool))
    (guess : g≤B) (fit : ∀ z∈[unary seen.length,encodeTuple v,(pool seen.length).1,(pool seen.length).2,pk,
      tableWord (rows pool pk g 0 seen)],z.length≤B) :
    (router (appendP B g).block).run (encodeTuple [unary seen.length,encodeTuple v,(pool seen.length).1,
      (pool seen.length).2,pk,tableWord (rows pool pk g 0 seen)])=
      PMF.pure (tableWord (rows pool pk g 0 (seen++[v]))) := by
  exact Foundations.MerkleVisitInsert.insertion B g pool pk seen v guess fit
