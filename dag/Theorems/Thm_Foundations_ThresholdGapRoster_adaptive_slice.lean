import Definitions.Def_Foundations_ThresholdGapRoster

open Foundations
open Foundations.ThresholdGapRoster
open Cslib
variable {N : ℕ} {C D W : Type} [DecidableEq D]
open Foundations.ThresholdGapRoster

theorem Foundations.ThresholdGapRoster.adaptive_slice (J L : Finset (Fin N)) (t : ℕ) (tag : D) (bad : W) (op : Q N C D → PMF W)
    (A : Program N C D W Bool) (s : Finset (Fin N)) :
    (ProbOracleComp.runWith (oracle t L tag bad op) A s).map (observe J)=
      (ProbOracleComp.runWith (oracle t L tag bad (restricted J tag bad op)) A s).map (observe J) := by
  sorry
