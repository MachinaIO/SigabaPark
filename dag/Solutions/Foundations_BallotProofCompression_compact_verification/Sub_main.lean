import Definitions.Def_Foundations_BallotProofCompression

open Foundations
open Cslib ElGamalStatementSigma Crypto.Protocols.SigmaProtocol
open Foundations.BallotProofCompression

theorem solution {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [AddCommGroup C] [Fintype C] [DecidableEq C] (g : G) (ι : C ↪ ZMod q) (H : Cipher G → First G → C)
    (y : Cipher G) (u : Ticket C q) : accepts g ι H y u ↔
    ∃ t c, (bitP g ι).accept (choices g y) t c (reply u) ∧ H y t=c ∧ compact c (reply u)=u := by
  classical
  exact BallotProofCompression.expanded g ι H y u
