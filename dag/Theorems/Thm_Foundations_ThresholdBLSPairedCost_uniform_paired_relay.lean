import Definitions.Def_Foundations_ThresholdBLSPairedCost

open Foundations
open Foundations.ThresholdBLSPairedCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine EtMR CSM ElGamalM GGMHM
open SigChallengeIDPublicSign (stage clean budget)
open ThresholdBLSDoublePort (keep finish)
open ThresholdBLSPairedHost (ports work clock cap machine)

theorem Foundations.ThresholdBLSPairedCost.uniform_paired_relay : ∃ C d : ℕ,∀ (A : Machine 2) (L : ℕ),
    (machine A L).cost ≤ C*(A.cost+L+1)^d := by
  sorry
