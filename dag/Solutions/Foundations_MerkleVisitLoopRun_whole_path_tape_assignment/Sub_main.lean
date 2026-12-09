import Definitions.Def_Foundations_MerkleVisitLoopRun

open Foundations Foundations.MerkleVisitLoopRun SigabaNeo Foundations.MerkleVisitLoop
open Foundations.MerkleSlotSimulation (Visits)
open Foundations.MerkleVisitTable (rows)
open Foundations.Cascade.RedLookup (tableWord)

theorem solution (B g : ℕ) (pool : ℕ → (List Bool) × (List Bool)) (pk : (List Bool)) (seen : Visits (List Bool)) (v p tail : List (List Bool))
    (guess : g≤B) (safe : Safe B g p.length (physical pool pk g seen v p tail)) :
    (machine B g p.length).run (encodeTuple (fields (physical pool pk g seen v p tail)))=
      PMF.pure (encodeTuple [unary (seen.length+p.length),encodeTuple tail,tableWord (rows pool pk g 0
        (seen++IndexedSignatureTree.touched v p))]) := by
  exact Foundations.MerkleVisitLoopRun.assignment B g pool pk seen v p tail guess safe
