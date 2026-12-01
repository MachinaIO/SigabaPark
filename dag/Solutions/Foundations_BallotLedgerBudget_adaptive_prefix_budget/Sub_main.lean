import Definitions.Def_Foundations_BallotLedgerBudget

open Foundations
open SigabaNeo Cslib ROM BallotLedgerTape
open Foundations.BallotLedgerBudget

theorem solution {G : Type} [DecidableEq G] (e : Key G ↪ Word) (K t m : ℕ) (s : Ledger G) (xs : List (Key G × Word))
    (num : xs.length≤m) (width : ∀ row∈xs,(e row.1).length≤K ∧ row.2.length≤t)
    (a : Key G) (ha : (e a).length≤K) :
    let L := (FSCacheTape.wire (table e s)).length
    let B := cap K t L m
    let M := hashTape (s.length+m) B t
    let u := trace s xs
    M.run (encodeTuple [e a,FSCacheTape.wire (table e u)])=(uniformWord t).map (fun w => encode e (rawStep u a w)) ∧
      m*M.cost≤m*budget s.length m B t := by
  classical
  exact BallotLedgerBudget.uniform e K t m s xs num width a ha
