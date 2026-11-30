import Definitions.Def_Foundations_ThresholdDKGDistributedGame

open Foundations
open Foundations.ThresholdDKGDistributedGame
open Cslib.Probability.PMF ThresholdDealerSharing ThresholdDKGPublicSim ThresholdFeldmanSharing ThresholdElGamalFull
variable {q k N h J : ℕ} [Fact q.Prime] {G S Ct : Type} [CommGroup G] [Fintype Ct]
variable (g : G) (x : Fin N → ZMod q) (L : Finset (Fin N)) (enum : Fin J ≃ Dealers h × Fin N)
variable (enc : S → Fin N → ZMod q → PMF Ct) (mal : S → Vec q k)
open Foundations.ThresholdDKGDistributedGame

theorem solution (hg : g^q=1) (setup : PMF S) (test : Test S G Ct k N h q) (ε : ℝ)
    (bound : ∀ i : Fin J,
      let E := ThresholdDKGEncryptionHybrid.embed (seed setup) (encryptAt enum enc) (replaceAt L enum)
        (plain x enum) 0 (observe g x enum mal test) i
      |(E false true).toReal-(E true true).toReal|≤ε) :
    |(real g x L enum enc mal setup test true).toReal-(ideal g x L enum enc mal setup test true).toReal|≤J*ε := by
  apply Foundations.ThresholdDKGDistributedGame.security (hg:=hg) (setup:=setup) (test:=test) (ε:=ε) (bound:=bound) <;> assumption
