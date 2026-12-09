import Definitions.Def_Foundations_BallotLedgerTape

open Foundations
open SigabaNeo Cslib ROM BallotElectionHybrid BallotProofGeneration BallotProofCompression
open ElGamalStatementSigma SigabaNeo.Lattices.Algo
open Foundations.BallotLedgerTape

theorem solution {G : Type} [DecidableEq G] (e : Key G ↪ Word) (s : Ledger G) (a : Key G) (m B t : ℕ)
    (rows : s.length ≤ m) (ht : t ≤ B) (ha : (e a).length ≤ B) (hs : (FSCacheTape.wire (table e s)).length ≤ B) :
    (hashTape m B t).run (encodeTuple [e a,FSCacheTape.wire (table e s)])=
      (uniformWord t).map (fun w => encode e (rawStep s a w)) ∧
    (hashTape m B t).cost ≤ GGMHM.KM*(400*(m+1)*(FSCacheTape.bound B+1)+3*t)^2 := by
  classical
  exact BallotLedgerTape.tape e s a m B t rows ht ha hs
