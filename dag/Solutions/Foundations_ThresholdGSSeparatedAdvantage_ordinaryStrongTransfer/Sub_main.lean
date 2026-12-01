import Definitions.Def_Foundations_ThresholdGSSeparatedAdvantage

open Foundations Foundations.ThresholdGSSeparatedAdvantage
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSPrintedRelation ThresholdElGamalFull
open ThresholdGSProgrammedShares ThresholdGSProgrammedExecution ThresholdGSProgrammedTransfer ROMProofQueryGame
open Cslib.Crypto.Protocols.SecretSharing Probability
open scoped ENNReal
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

theorem solution (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g : G)
    (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (hL : L.card=p.threshold)
    (I : Suite G q) (order : ∀ v : G,v^q=1) (h : ROM.Params) (np : NIProof.Params)
    (impl : ROMNIProof.Implementation) (sim : Simulator) (A : Adv q L G)
    (H : Word → Word) (ε : ℝ) (he : 0≤ε) (Q D : ℕ) (pos : 1≤D)
    (ec : ∀ pk m d,(enc I g pk m d).IsQueryBounded D)
    (vc : ∀ ct d,(checkCT I ct d).IsQueryBounded D) (ac : ∀ pk us cs,(A pk us cs).IsQueryBounded Q)
    (bad : ∀ x s, (Simulator.step sim.oracle (NIProof.paramsWord (cipherRelation desc exp code g) np) x s).toOuterMeasure
      {r | r ≠ (H x,s)} ≤ ENNReal.ofReal ε) :
    let B := client exp code p L I g A
    let pw := NIProof.paramsWord (cipherRelation desc exp code g) np
    let R := fun b => rate ((ThresholdGSProgrammedShares.real desc exp code g h np impl (B b)).map assoc)
    let Z := fun b => rate ((ThresholdGSProgrammedShares.simulated desc exp code g np sim (B b)).map assoc)
    let U := fun b => rate (ThresholdGSSeparatedReduction.strong p L code (Simulator.step sim.proof pw) I H g b A sim.initial)
    ∃ b : Bool, |R true-R false| ≤ |U true-U false|+2*|R b-Z b|+2*(Q*(D*ε)) := by
  exact Foundations.ThresholdGSSeparatedAdvantage.transfer desc exp code g p L hL I order h np impl sim A H ε he Q D pos ec vc ac bad
