import Definitions.Def_Foundations_ThresholdBLSAccountDriver

open Foundations
open Foundations.ThresholdBLSAccountDriver
open SigabaNeo Cslib Turing

theorem solution (A : Machine 2) (key view reply : ℕ) :
    (machine A key view reply).cost≤(2*key+39)*
      ((2+3*(view+3)*(7+(view+3)))*((reply+29)*(2*(A.time+2)^2*A.cost))) := by
  apply Foundations.ThresholdBLSAccountDriver.cost <;> assumption
