import Definitions.Def_Foundations_BallotProofGeneration

open Foundations
open Cslib ElGamalStatementSigma BallotProofCompression Probability.PMF
open Foundations.BallotProofGeneration

theorem solution {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [AddCommGroup C] [Fintype C] [DecidableEq C] (g : G) (ι : C ↪ ZMod q) (key : G) (r : ZMod q) (b : Bool) (tab : Log G C) :
    programmed g ι key r b tab=simulated g ι (encrypt g key r b) tab := by
  classical
  exact BallotProofGeneration.fresh_law g ι key r b tab
