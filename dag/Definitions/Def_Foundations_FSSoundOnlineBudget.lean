import Definitions.Def_Foundations_FSOnlineBound
import Definitions.Def_Foundations_FSDispatchCost
import Definitions.Def_Foundations_FSIndexTape

/-! Uniform cost of the actual two-port machine in the online soundness
experiment, including sampling the slot and checking the final verifier query. -/
namespace Foundations.FSSoundOnlineBudget
open SigabaNeo Cslib ROM SigmaProtocol FSOnlineBound
open scoped ENNReal
def width (h : ROM.Params) (A : Machine 1) := h.maxInput+h.outLen+A.cost+2

theorem clock (h : ROM.Params) (A : Machine 1) :
    (FSOnlineSound.machine h A (Nat.clog 2 (A.time+1))).cost ≤ 400000*(width h A)^8 := by
  let k := Nat.clog 2 (A.time+1)
  let n := width h A
  have t : A.time+2≤n := by dsimp [n,width,Machine.cost];omega
  have a : A.cost≤n := by dsimp [n,width];omega
  have N : 2^k≤2*n := (FSIndexTape.coverage A.time).2.trans (by omega)
  have d : k≤n := (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=A.time+1)).le).trans (by omega)
  have f : FSDispatchCost.factor k ≤ 55*n^2 := by
    unfold FSDispatchCost.factor
    calc
      _ ≤ (n+1)*(2*n)+5*(2*n)*(2*n+2)+n+4 := by gcongr
      _ ≤ _ := by nlinarith
  have cap : FSFinalPort.cap h A + 29 ≤ 50*n := by
    unfold FSFinalPort.cap FSSessionBounds.room
    dsimp [n,width,Machine.cost] at *;omega
  apply (FSDispatchCost.cost k 0 (FSFinalPort.machine h A)).trans
  calc
    _ ≤ (55*n^2*(55*n^2+1)+55*n^2)*(50*n*(2*n^2*n)) := by
      apply Nat.mul_le_mul
      · gcongr
      · exact (FSFinalPort.cost h A).trans (by gcongr)
    _ ≤ _ := by dsimp only [n] at *;nlinarith [show 1≤n^2 by rw [sq];nlinarith,show n^6≤n^8 by exact Nat.pow_le_pow_right (by omega) (by decide : 6≤8)]

end Foundations.FSSoundOnlineBudget
