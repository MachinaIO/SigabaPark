import Definitions.Def_Foundations_ThresholdVESSDistributed

open Foundations
open Foundations.ThresholdVESSDistributed
open Cslib Cslib.Probability.PMF ThresholdDKGDistributedGame ThresholdFeldmanSharing ThresholdElGamalFull
open ThresholdDKGPublicSim (Vec)
variable {q k N h J d : ℕ} [Fact q.Prime] {G S : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype G]
variable (g : G) (keys : S → Fin N → G) (x : Fin N → ZMod q) (enum : Fin J ≃ Dealers h × Fin N)
open Foundations.ThresholdVESSDistributed

theorem solution (setup : PMF S) (hw : q≤2^d) (L : Finset (Fin N)) (mal : S → Vec q k)
    (order : Fin (h+1) ≃ Dealers h) (env : ThresholdDKGTranscript.Env N k h q S (Multiplicative G) (Ct d G) (Proof G q N d))
    (hg : (Multiplicative.ofAdd g)^q=1) (ε : ℝ)
    (ind : ∀ i : Fin J,
      let E : Bool → PMF Bool := ThresholdDKGEncryptionHybrid.embed (seed setup)
        (encryptAt enum (ThresholdDKGTranscript.enc (draw (d:=d) g keys))) (replaceAt L enum) (plain x enum) 0
        (observe (Multiplicative.ofAdd g) x enum mal (ThresholdDKGTranscript.simulated (sim g keys x) env order)) i
      |(E false true).toReal-(E true true).toReal|≤ε) :
    |(ThresholdDKGTranscript.real (Multiplicative.ofAdd g) x enum (draw (d:=d) g keys) mal (honest g keys x enum) env order setup true).toReal-
      (ThresholdDKGDistributedGame.ideal (Multiplicative.ofAdd g) x L enum (ThresholdDKGTranscript.enc (draw (d:=d) g keys)) mal setup
        (ThresholdDKGTranscript.simulated (sim g keys x) env order) true).toReal|≤J*ε := by
  apply Foundations.ThresholdVESSDistributed.security (setup:=setup) (hw:=hw) (L:=L) (mal:=mal) (order:=order) (env:=env) (hg:=hg) (ε:=ε) (ind:=ind) <;> assumption
