import Definitions.Def_Foundations_BallotAdaptivePrivacy

open Foundations
open Cslib SigabaNeo ROM Interactive Probability FiatShamirROMProgramming
open BallotProofCompression BallotProofGeneration ElGamalStatementSigma
open scoped ENNReal
open Foundations.BallotAdaptivePrivacy

theorem solution {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [AddCommGroup C] [Fintype C] [DecidableEq C] (g : G) (ι : C ↪ ZMod q) (inj : Function.Injective (fun z : ZMod q => z • g))
    (K : Codec G C q) (A : Machine 2) (w : Word) (n k : ℕ) (s : Log G C)
    (total : (A.machine.runOracle A.time w).IsQueryBounded n)
    (proofs : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost) (A.machine.runOracle A.time w) k) :
    CloseTo (A.runWith (serve g ι K false) w s) (A.runWith (serve g ι K true) w s)
      (k*((s.length+n : ℕ)*(q : ℝ≥0∞)⁻¹)) := by
  classical
  exact BallotAdaptivePrivacy.adaptive g ι inj K A w n k s total proofs
