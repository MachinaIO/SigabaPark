import Definitions.Def_Foundations_ThresholdGSProgrammedTransfer

open Foundations Foundations.ThresholdGSProgrammedTransfer
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSProgrammedShares ThresholdElGamalFull
open ThresholdGSProgrammedExecution ThresholdGSPrintedRelation ROMProofQueryGame
open Cslib.Crypto.Protocols.SecretSharing
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

theorem solution (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g : G)
    (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (hL : L.card=p.threshold)
    (I : Suite G q) (order : ∀ v : G,v^q=1) (h : ROM.Params) (np : NIProof.Params)
    (impl : ROMNIProof.Implementation) (sim : Simulator) (A : Adv q L G) :
    let B := client exp code p L I g A
    let pw := NIProof.paramsWord (cipherRelation desc exp code g) np
    let R := fun b => rate ((ThresholdGSProgrammedShares.real desc exp code g h np impl (B b)).map assoc)
    let Z := fun b => rate ((ThresholdGSProgrammedShares.simulated desc exp code g np sim (B b)).map assoc)
    let T := fun b => rate (ThresholdGSSharedStrong.reduced p L code (Simulator.step sim.proof pw) I
      (Simulator.step sim.oracle pw) g b A sim.initial)
    ∃ b : Bool, |R true-R false| ≤ |T true-T false|+2*|R b-Z b| := by
  exact Foundations.ThresholdGSProgrammedTransfer.bound desc exp code g p L hL I order h np impl sim A
