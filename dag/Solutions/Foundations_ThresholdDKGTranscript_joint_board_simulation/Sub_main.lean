import Definitions.Def_Foundations_ThresholdDKGTranscript

open Foundations
open Foundations.ThresholdDKGTranscript
open ThresholdDKGPublicSim Cslib.Probability.PMF ThresholdDKGDistributedGame ThresholdDealerSharing ThresholdFeldmanSharing ThresholdElGamalFull
variable {q k N h J : ℕ} [Fact q.Prime] {G S Ct Coins π : Type} [CommGroup G] [Fintype Ct] [Fintype Coins] [Fintype π]
variable (g : G) (x : Fin N → ZMod q) (L : Finset (Fin N)) (enum : Fin J ≃ Dealers h × Fin N)
variable (draw : S → Fin N → ZMod q → PMF (Ct × Coins)) (mal : S → Vec q k)
variable (realProof : Record q k h J S Ct Coins → Dealers h → PMF π)
variable (simProof : S → Board N k h G Ct → Dealers h → PMF π)
variable (env : Env N k h q S G Ct π)
variable (order : Fin (h+1) ≃ Dealers h)
open Foundations.ThresholdDKGTranscript

theorem solution (hg : g^q=1) (setup : PMF S) (ε δ : ℝ)
    (zk : ∀ i : Fin (h+1), let E := slot g x enum draw mal realProof simProof env order setup i
      |(E false true).toReal-(E true true).toReal|≤δ)
    (ind : ∀ i : Fin J,
      let E := ThresholdDKGEncryptionHybrid.embed (seed setup) (encryptAt enum (enc draw)) (replaceAt L enum)
        (plain x enum) 0 (observe g x enum mal (simulated simProof env order)) i
      |(E false true).toReal-(E true true).toReal|≤ε) :
    |(real g x enum draw mal realProof env order setup true).toReal-
      (ThresholdDKGDistributedGame.ideal g x L enum (enc draw) mal setup (simulated simProof env order) true).toReal|≤
        (h+1:ℕ)*δ+J*ε := by
  apply Foundations.ThresholdDKGTranscript.security (hg:=hg) (setup:=setup) (ε:=ε) (δ:=δ) (zk:=zk) (ind:=ind) <;> assumption
