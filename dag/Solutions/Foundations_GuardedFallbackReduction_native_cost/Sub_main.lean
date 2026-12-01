import Definitions.Def_Foundations_GuardedFallbackReduction

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib
open GuardedStateRelay (W)
open GuardedFallbackMachine (serve finish joint)
open Foundations.GuardedFallbackReduction

theorem solution (E : Machine) (H : ℕ) (b : Bool) (A : Machine 1) (pw : W) :
    let T := (driver A pw).time
    (reduction E H b A pw).cost≤
      (InlineFwd.fwdFactor0 (GuardedFallbackMachine.family E T H b) (GuardedFallbackMachine.clock E T H b)
        (T+H+1) (GuardedPrefixHost.enc (some [])).length*InlineFwd.wsFactor (GuardedPrefixHost.enc (some [])).length)*
      (4*(1+pw.length+A.cost+39)^7) := by
  exact Foundations.GuardedFallbackReduction.cost E H b A pw
