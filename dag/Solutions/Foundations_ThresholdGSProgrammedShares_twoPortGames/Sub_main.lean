import Definitions.Def_Foundations_ThresholdGSProgrammedShares

open Foundations Foundations.ThresholdGSProgrammedShares
open SigabaNeo Cslib ROM ThresholdElGamalFull ThresholdGSROMProofShares ROMProofQueryGame
open ThresholdGSROMCCA Cslib.Crypto.Protocols.SecretSharing ThresholdGSPrintedRelation
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

theorem solution (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g : G)
    (h : ROM.Params) (p : NIProof.Params) (I : ROMNIProof.Implementation) (sim : Simulator) (B : Machine 2) :
    let R := cipherRelation desc exp code g
    let prog := B.machine.runOracle B.time (NIProof.paramsWord R p)
    real desc exp code g h p I prog = ROMProofQueryGame.real h R p I B ∧
    simulated desc exp code g p sim prog = ROMProofQueryGame.simulated R p sim B := by
  exact Foundations.ThresholdGSProgrammedShares.machine_games desc exp code g h p I sim B
