import Definitions.Def_Foundations_MerkleSessionAllocation

open Foundations
open Foundations.MerkleSessionAllocation SigabaNeo MerkleVisitLoopRun MerkleSlotSimulation MerkleVisitTable Cascade.RedLookup

theorem solution (Q d h k : ℕ) (pool : ℕ → (List Bool) × (List Bool)) (pk : (List Bool)) (g : ℕ) (seen : Visits (List Bool)) (p : List (List Bool))
    (guess : g≤Q*d) (past : seen.length≤Q*d) (depth : p.length=d) (path : (encodeTuple p).length≤h)
    (paths : ∀ v∈seen,(encodeTuple v).length≤h) (key : pk.length≤k)
    (fit : ∀ j,(pool j).1.length≤k ∧ (pool j).2.length≤k) :
    (machine (width Q d h k) g d).run (encodeTuple (MerkleVisitLoop.fields (physical pool pk g seen [] p [])))=
      PMF.pure (encodeTuple [unary (seen.length+d),encodeTuple [],tableWord (rows pool pk g 0
        (seen++IndexedSignatureTree.touched [] p))]) := by
  exact Foundations.MerkleSessionAllocation.clock Q d h k pool pk g seen p guess past depth path paths key fit
