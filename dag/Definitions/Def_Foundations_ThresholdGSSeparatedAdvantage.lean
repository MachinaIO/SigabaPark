import Definitions.Def_Foundations_ThresholdGSSeparatedReduction

/-! # Corrected threshold GS advantage with an ordinary strong challenger
The ordinary challenger and the local share prover have separate state. The
programming loss charges a public hash transition whenever it changes the
simulator's private proof state or disagrees with the external oracle. -/
namespace Foundations.ThresholdGSSeparatedAdvantage
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSPrintedRelation ThresholdElGamalFull
open ThresholdGSProgrammedShares ThresholdGSProgrammedExecution ThresholdGSProgrammedTransfer ROMProofQueryGame
open Cslib.Crypto.Protocols.SecretSharing Probability
open scoped ENNReal
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

theorem transfer (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g : G)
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
  intro B pw R Z U
  let T := fun b => rate (ThresholdGSSharedStrong.reduced p L code (Simulator.step sim.proof pw) I
    (Simulator.step sim.oracle pw) g b A sim.initial)
  have gap (b : Bool) : |T b-U b|≤Q*(D*ε) := by
    have hb := ThresholdGSSeparatedReduction.reducedLoss p L code (Simulator.step sim.proof pw) I H
      (Simulator.step sim.oracle pw) g b A sim.initial (ENNReal.ofReal ε) bad D pos ec vc Q ac
    have hf := hb.map Prod.fst
    have num : ENNReal.ofReal ((Q:ℝ)*(D*ε)) = Q*(D*ENNReal.ofReal ε) := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)];simp
    rw [←num] at hf
    exact (by simpa only [T,U,rate,PMF.toOuterMeasure_apply_singleton] using
      CloseTo.abs_toReal_sub_le (by positivity : 0≤(Q:ℝ)*(D*ε)) hf ({true} : Set Bool))
  obtain ⟨b,base⟩ := ThresholdGSProgrammedTransfer.bound desc exp code g p L hL I order h np impl sim A
  change |R true-R false| ≤ |T true-T false|+2*|R b-Z b| at base
  have t := abs_sub_le (T true) (U true) (T false)
  have f := abs_sub_le (U true) (U false) (T false)
  rw [abs_sub_comm (U false) (T false)] at f
  exact ⟨b,by linarith [gap true,gap false]⟩

end Foundations.ThresholdGSSeparatedAdvantage
