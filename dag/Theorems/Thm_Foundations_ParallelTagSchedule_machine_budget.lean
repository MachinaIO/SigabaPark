import Definitions.Def_Foundations_ParallelTagSchedule

set_option maxHeartbeats 1200000
open Foundations
open PRFOutputBlocks
open SigabaNeo Turing Cslib MRoutine Schedule
open PRFOutputBlocks.Reduction (good collect_bound)
open Foundations.ParallelTagSchedule

theorem Foundations.ParallelTagSchedule.machine_budget (s : ℕ) (p : PRF.Params) (t : ℕ) (e : Fin t → (Fin p.inLen → Bool)) (A : Machine) :
    (red s p t e A).cost ≤ factor s p t e * A.cost := by
  sorry
