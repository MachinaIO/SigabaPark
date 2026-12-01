import Definitions.Def_Foundations_FSSoundOnlineBudget

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FSOnlineBound
open scoped ENNReal
open Foundations.FSSoundOnlineBudget

theorem Foundations.FSSoundOnlineBudget.uniform_cost  (h : ROM.Params) (A : Machine 1) :
    (FSOnlineSound.machine h A (Nat.clog 2 (A.time+1))).cost ≤ 400000*(width h A)^8 := by
  sorry
