import Definitions.Def_Foundations_ThresholdVESSDistributed

open Foundations
open Foundations.ThresholdVESSDistributed
open Cslib Cslib.Probability.PMF ThresholdDKGDistributedGame ThresholdFeldmanSharing ThresholdElGamalFull
open ThresholdDKGPublicSim (Vec)
variable {q k N h J d : ℕ} [Fact q.Prime] {G S : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype G]
variable (g : G) (keys : S → Fin N → G) (x : Fin N → ZMod q) (enum : Fin J ≃ Dealers h × Fin N)
open Foundations.ThresholdVESSDistributed

theorem solution (setup : PMF S) (hw : q≤2^d) (L : Finset (Fin N)) (mal : S → Vec q k)
    (order : Fin (h+1) ≃ Dealers h) (env : ThresholdDKGTranscript.Env N k h q S (Multiplicative G) (Ct d G) (Proof G q N d)) :
    ThresholdDKGTranscript.real (Multiplicative.ofAdd g) x enum (draw (d:=d) g keys) mal (honest g keys x enum) env order setup =
      ThresholdDKGDistributedGame.real (Multiplicative.ofAdd g) x L enum (ThresholdDKGTranscript.enc (draw (d:=d) g keys)) mal setup
        (ThresholdDKGTranscript.simulated (sim g keys x) env order) := by
  apply Foundations.ThresholdVESSDistributed.board (setup:=setup) (hw:=hw) (L:=L) (mal:=mal) (order:=order) (env:=env) <;> assumption
