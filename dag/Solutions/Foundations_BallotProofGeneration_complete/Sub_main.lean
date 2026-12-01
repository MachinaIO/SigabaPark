import Definitions.Def_Foundations_BallotProofGeneration

open Foundations
open Cslib ElGamalStatementSigma BallotProofCompression Probability.PMF
open Foundations.BallotProofGeneration

theorem solution {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [AddCommGroup C] [Fintype C] [DecidableEq C] (g : G) (ι : C ↪ ZMod q) (H : Cipher G → First G → C) (key : G) (r : ZMod q) (b : Bool) :
    ∀ u ∈ (prove g ι H key r b).support, accepts g ι H (encrypt g key r b) u := by
  classical
  exact BallotProofGeneration.correct g ι H key r b
