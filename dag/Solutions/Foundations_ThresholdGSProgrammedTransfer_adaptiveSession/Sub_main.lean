import Definitions.Def_Foundations_ThresholdGSProgrammedTransfer

open Foundations Foundations.ThresholdGSProgrammedTransfer
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSProgrammedShares ThresholdElGamalFull
open ThresholdGSProgrammedExecution ThresholdGSPrintedRelation ROMProofQueryGame
open Cslib.Crypto.Protocols.SecretSharing
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

theorem solution (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g : G)
    (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (hL : L.card=p.threshold)
    (I : Suite G q) (order : ∀ v : G,v^q=1) (np : NIProof.Params) (sim : Simulator)
    (A : Adv q L G) (bit : Bool) :
    let pw := NIProof.paramsWord (cipherRelation desc exp code g) np
    (ThresholdGSProgrammedShares.simulated desc exp code g np sim (client exp code p L I g A bit)).map assoc =
      ThresholdGSSharedStrong.reduced p L code (Simulator.step sim.proof pw) I
        (Simulator.step sim.oracle pw) g bit A sim.initial := by
  exact Foundations.ThresholdGSProgrammedTransfer.session desc exp code g p L hL I order np sim A bit
