import Definitions.Def_Foundations_FSDispatchCost
import Definitions.Def_Foundations_FSIndexTape

/-! # Uniform polynomial cost of verifier-inclusive random-oracle dispatch
A single compiled machine selects a pivot covering all guest calls and
the final verifier. Its description length and clock together satisfy an
explicit quartic overhead, uniformly in the number of oracle ports. -/
namespace Foundations.FSClockDispatch
open Cslib SigabaNeo FSRandomDispatch FSDispatchCost
theorem uniform {ops : ℕ} (port : Fin ops) (A : Machine ops) :
    (machine (Nat.clog 2 (A.time+1)) port A).cost ≤ 4000*(A.time+2)^4*A.cost := by
  let T := A.time
  let k := Nat.clog 2 (T+1)
  have n : 2^k≤2*(T+1) := (FSIndexTape.coverage T).2
  have h : k≤T+1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have fac : factor k≤60*(T+2)^2 := by
    unfold factor
    calc
      _ ≤ (T+1+1)*(2*(T+1))+5*(2*(T+1))*(2*(T+1)+2)+(T+1)+4 := by gcongr
      _ ≤ _ := by nlinarith
  apply (cost k port A).trans
  apply Nat.mul_le_mul_right
  calc
    _ ≤ (60*(T+2)^2)*(60*(T+2)^2+1)+60*(T+2)^2 := by gcongr
    _ ≤ 4000*(T+2)^4 := by
      have e : (T+2)^2≤(T+2)^4 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith
end Foundations.FSClockDispatch
