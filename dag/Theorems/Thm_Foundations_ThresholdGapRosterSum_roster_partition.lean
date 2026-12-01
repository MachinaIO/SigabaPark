import Definitions.Def_Foundations_ThresholdGapRosterSum

open Foundations
open Foundations.ThresholdGapRosterSum
open Cslib ThresholdGapRoster
variable {N : ℕ} {C D W : Type} [DecidableEq D]
open Foundations.ThresholdGapRosterSum

theorem Foundations.ThresholdGapRosterSum.roster_partition (μ : PMF (Bool × Finset (Fin N))) (t : ℕ) (h : ∀ z∈μ.support,z.2.card<t) :
    (μ.map Prod.fst true).toReal=∑ J∈sets N t,((μ.map (observe J)) true).toReal := by
  sorry
