import Definitions.Def_Foundations_IDDispatchCall
/-! # Uniform resources for a routed external call
The estimate charges the full ternary tape alphabet factor of the enclosing
machine as well as its state count and clock. Both modes and every source
channel share the same coefficient and exponent. -/
namespace Foundations.IDDispatchResources
open SigabaNeo MerkleBounds EtMR MRoutine
structure Setting where
  input : IDRequestRoute.Arg
  mode : Bool
  channel : Fin 4
  limit : ℕ
  capacity : ℕ
def size (s : Setting) := IDRequestRoute.size s.input+s.limit+s.capacity
noncomputable def decider (s : Setting) := ((IDRequestRoute.route s.mode s.channel).gate s.input).M
noncomputable def envelope (s : Setting) := (decider s).cost + s.capacity
private theorem decision : Poly size (fun s => (decider s).cost) := by
  obtain ⟨K,d,h⟩ := IDRequestRoute.uniform
  refine ⟨K,d,fun s => (h s.input s.mode s.channel).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  unfold size
  omega
theorem uniform : ∃ K d : ℕ,∀ (s : Setting) {ops : ℕ} (op : Fin ops),
    let D := decider s
    let H := fwdF (IDDispatchCall.engine D op s.limit) (IDDispatchCall.clock D (envelope s) s.limit)
    3^(nT D)+Fintype.card H.State+H.time ≤ K*(size s+1)^d := by
  have l : Poly size Setting.limit := linear (by intro s;unfold size;omega)
  have c : Poly size Setting.capacity := linear (by intro s;unfold size;omega)
  let cost := fun s => (decider s).cost
  have a : Poly size cost := decision
  have b : Poly size envelope := a.add c
  let bound := fun s => 3^48*cost s^2+(20*cost s^2+60*(s.limit+1)+80)+
    (30*cost s^2+2*envelope s+(s.limit+1)*(2*(envelope s+(s.limit+1))+5)+4*envelope s+3*s.limit+24)
  have poly : Poly size bound := by
    unfold bound
    repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  obtain ⟨K,d,h⟩ := poly
  refine ⟨K,d,fun s ops op => ?_⟩
  let D := decider s
  have hm := IDDispatchCall.resources D op s.limit (envelope s)
  have tapes := GGMRoutine.pow_tapes_le' D
  have ternary : 3^(nT D)≤3^48*D.cost^2 := by
    rw [show nT D=48+(D.tapes+D.tapes) by unfold nT mTapes;omega,pow_add,pow_add,←sq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tapes 2)
  apply LE.le.trans _ (h s)
  exact Nat.add_le_add (Nat.add_le_add ternary hm.2) hm.1
end Foundations.IDDispatchResources
