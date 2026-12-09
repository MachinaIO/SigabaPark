import Definitions.Def_Foundations_BallotBoardIntegrity

open Foundations
open Cslib Probability.PMF BallotProofCompression BallotProofGeneration ElGamalStatementSigma
open BallotElectionHybrid BallotElectionBits ElGamalBitCoins
open Foundations.BallotBoardIntegrity

theorem solution {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype G] (g : G) (ord : addOrderOf g=q) (sk : ZMod q) (width : ℕ)
    (bs : List Bool) (small : bs.length<q) (tab : Log G (ZMod q)) (u : Board G (ZMod q) q)
    (hu : u∈(BallotElectionBits.run g width (sk • g) bs ([],tab)).support) :
    checked g u ∧ BallotTallyRange.recover g (aggregate sk u) bs.length=some (bs.map Bool.toNat).sum := by
  classical
  exact BallotBoardIntegrity.count g ord sk width bs small tab u hu
