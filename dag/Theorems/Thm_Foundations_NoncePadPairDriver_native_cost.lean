import Definitions.Def_Foundations_NoncePadPairDriver

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib
open NoncePadPairJournal (W)
open Foundations.NoncePadPairDriver

theorem Foundations.NoncePadPairDriver.native_cost (p : NonceMAC.Params) (A : Machine 1) :
    (NoncePadPairJournal.machine p A).cost≤4*(1+(NonceMAC.paramsWord p).length+A.cost+39)^7 := by
  sorry
