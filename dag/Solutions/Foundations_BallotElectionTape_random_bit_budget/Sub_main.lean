import Definitions.Def_Foundations_BallotElectionTape

open Foundations
open SigabaNeo Cslib Probability.PMF SigabaNeo.Lattices.Algo
open BallotElectionHybrid BallotElectionBits BallotProofGeneration ElGamalBitCoins
open Foundations.BallotElectionTape

theorem solution {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype G] (g : G) (width : ℕ) (bs : List Bool) (s : Board G (ZMod q) q) (A : Observe G (ZMod q) q) :
    (BitString.uniformList ((1+5*bs.length)*width)).bind (fun w =>
      let result := bulletin g width bs s w
      A result.1 result.2)=BallotElectionBits.game g width s A bs := by
  classical
  exact BallotElectionTape.execute g width bs s A
