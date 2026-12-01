import Definitions.Def_Foundations_ThresholdGapRoster

open Foundations
open Foundations.ThresholdGapRoster
open Cslib
variable {N : ℕ} {C D W : Type} [DecidableEq D]
open Foundations.ThresholdGapRoster

theorem solution (J L : Finset (Fin N)) (t : ℕ) (tag : D) (bad : W) (op : Q N C D → PMF W)
    (A : Program N C D W Bool) (s : Finset (Fin N)) :
    (ProbOracleComp.runWith (oracle t L tag bad op) A s).map (observe J)=
      (ProbOracleComp.runWith (oracle t L tag bad (restricted J tag bad op)) A s).map (observe J) := by
  apply Foundations.ThresholdGapRoster.slice (J:=J) (L:=L) (t:=t) (tag:=tag) (bad:=bad) (op:=op) (A:=A) (s:=s) <;> assumption
