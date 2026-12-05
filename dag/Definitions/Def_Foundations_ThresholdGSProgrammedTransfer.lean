import Definitions.Def_Foundations_ThresholdGSProgrammedExecution

/-! # Threshold GS proof replacement with a shared programmable challenger

The ZK client makes witness-bearing calls in the real game and shares the hash
and proof simulator's state across all encryption and validation calls in the
simulated game. The resulting strong game gives the reducer the ordinary
strong response, with the same shared simulated hash inside the challenger. -/
namespace Foundations.ThresholdGSProgrammedTransfer
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSProgrammedShares ThresholdElGamalFull
open ThresholdGSProgrammedExecution ThresholdGSPrintedRelation ROMProofQueryGame
open Cslib.Crypto.Protocols.SecretSharing
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

theorem session (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g : G)
    (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (hL : L.card=p.threshold)
    (I : Suite G q) (order : ∀ v : G,v^q=1) (np : NIProof.Params) (sim : Simulator)
    (A : Adv q L G) (bit : Bool) :
    let pw := NIProof.paramsWord (cipherRelation desc exp code g) np
    (ThresholdGSProgrammedShares.simulated desc exp code g np sim (client exp code p L I g A bit)).map assoc =
      ThresholdGSSharedStrong.reduced p L code (Simulator.step sim.proof pw) I
        (Simulator.step sim.oracle pw) g bit A sim.initial := by
  intro pw
  rw [ThresholdGSSharedStrong.shared_hybrid p L hL _ _ _ _ g order]
  let H := Simulator.step sim.oracle pw
  let issue := Simulator.step sim.proof pw
  let E := typed desc exp code g issue H
  unfold ThresholdGSProgrammedShares.simulated client serialize
  rw [ProbOracleComp.runWith_simulate]
  change (ProbOracleComp.runWith E (proofClient p L I g A bit) sim.initial).map assoc = _
  simp only [proofClient,ThresholdGSSharedStrong.hybrid,ProbOracleComp.runWith_sample_bind,
    ProbComp.eval_uniform,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext a
  apply congrArg (PMF.bind _)
  funext r
  rw [play_law]
  congr 1
  funext z st
  exact port desc exp code I issue H g _ bit _ (fun v => power v a) z st

noncomputable def rate {S : Type} (d : PMF (Bool × S)) := ((d.map Prod.fst) true).toReal

theorem bound (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g : G)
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
  intro B pw R Z T
  have eq (b : Bool) : Z b=T b := congrArg rate (session desc exp code g p L hL I order np sim A b)
  rw [←eq,←eq]
  have ht := abs_sub_le (R true) (Z true) (R false)
  have hf := abs_sub_le (Z true) (Z false) (R false)
  rw [abs_sub_comm (Z false) (R false)] at hf
  by_cases le : |R true-Z true|≤|R false-Z false|
  · exact ⟨false,by linarith⟩
  · exact ⟨true,by linarith⟩

end Foundations.ThresholdGSProgrammedTransfer
