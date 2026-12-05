import Definitions.Def_Foundations_BallotLedgerTape

open Foundations
open SigabaNeo Cslib ROM BallotElectionHybrid BallotProofGeneration BallotProofCompression
open ElGamalStatementSigma SigabaNeo.Lattices.Algo
open Foundations.BallotLedgerTape

theorem solution {q : ℕ} [Fact q.Prime] {G : Type} [DecidableEq G] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] (t : ℕ) (s : Ledger G) (old : List (ElGamalStatementSigma.Cipher G × Ticket (ZMod q) q))
    (y : ElGamalStatementSigma.Cipher G) (first : First G) (z : ZMod q → ZMod q × ZMod q × ZMod q) :
    (uniformWord t).map (fun w =>
      let a := rawStep s (y,first) w
      let c := scalar q a.1
      ((y,compact c (z c))::old,typed q a.2))=
    (LinearSigma.draw q t).map (BallotElectionBits.install (old,typed q s) y first z) := by
  classical
  exact BallotLedgerTape.ballot_update t s old y first z
