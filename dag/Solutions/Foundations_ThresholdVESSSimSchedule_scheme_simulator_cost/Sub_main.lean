import Definitions.Def_Foundations_ThresholdVESSSimSchedule

open Foundations
open Foundations.ThresholdVESSSimSchedule
open SigabaNeo Cslib ThresholdElGamalFull PrimeShamirWords ThresholdVESSBitPlan
variable {q N d k P : ℕ} [Fact q.Prime] [NeZero P]
variable {G : Type} [AddCommGroup G] [Module (ZMod q) G]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)]
open Foundations.ThresholdVESSSimSchedule

theorem solution : ∃ K a : ℕ,∀ (q P N d w b t : ℕ) [Fact q.Prime],
    (machine q P N d w b t).cost≤K*(N*d+N+w+b+t+1)^a := by
  apply Foundations.ThresholdVESSSimSchedule.cost  <;> assumption
