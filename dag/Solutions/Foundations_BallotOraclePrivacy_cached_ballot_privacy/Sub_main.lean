import Definitions.Def_Foundations_BallotOraclePrivacy

open Foundations
open Cslib Probability.PMF Crypto.Protocols.SigmaProtocol SigmaCompose
open BallotProofCompression BallotProofGeneration ElGamalStatementSigma
open scoped ENNReal
open Foundations.BallotOraclePrivacy

theorem solution {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [AddCommGroup C] [Fintype C] [DecidableEq C] (g : G) (ι : C ↪ ZMod q) (inj : Function.Injective (fun z : ZMod q => z • g))
    (key : G) (r : ZMod q) (b : Bool) (tab : Log G C) :
    Probability.CloseTo (real g ι key r b tab) (simulated g ι (encrypt g key r b) tab)
      (tab.length*(q : ℝ≥0∞)⁻¹) := by
  classical
  exact BallotOraclePrivacy.privacy g ι inj key r b tab
