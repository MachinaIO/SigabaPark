import Definitions.Def_Foundations_SigncryptionGateCost

/-! # Uniform cost of the protected authenticated-encryption adversaries
The polynomial accounts for both compiled wrappers, admission on every
port, the retained input and local machines, and the external AE arity. -/
namespace Foundations.SigncryptionGatedAECost
open SigabaNeo Cslib ROM MerkleBounds SigncryptionAEPortCost
open SigncryptionGateMachine SigncryptionGateCost
noncomputable def wrap {n k : ℕ} (a : Args n k) (always select : Fin n → Bool) :=
  SigncryptionAEPorts.machine a.route a.M a.S a.L (machine always select a.L a.A) a.input a.init

theorem uniform (n k : ℕ) : ∃ K d : ℕ,∀ (a : Args n k) (always select : Fin n → Bool),
    (wrap a always select).cost≤K*(width a+1)^d := by
  let W := @width n k
  have c (i : ℕ) : Poly W (fun _ => i) := MerkleBounds.const i
  have ac : Poly W (fun a => a.A.cost) := linear (by intro a;dsimp [W,width];omega)
  have atime := ac.of_le (fun a => (show a.A.time≤a.A.cost by unfold Machine.cost;omega))
  have l : Poly W (fun a => a.L) := linear (by intro a;dsimp [W,width];omega)
  have s : Poly W (fun a => a.S) := linear (by intro a;dsimp [W,width];omega)
  have ip : Poly W (fun a => a.input.length) := linear (by intro a;dsimp [W,width];omega)
  have ini : Poly W (fun a => a.init.length) := linear (by intro a;dsimp [W,width];omega)
  have aux : Poly W (fun a => ∑ j,(a.M j).cost) := linear (by intro a;dsimp [W,width];omega)
  have Y : Poly W (fun a => SigncryptionGateCost.scale a.A.time a.L) := by
    unfold SigncryptionGateCost.scale count RejectionForward.work MRoutine.queryTime SigncryptionGatePort.budget
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  let G := fun a : Args n k => HashSignS.factK n n (3^21+n+1)*(SigncryptionGateCost.scale a.A.time a.L)^20*a.A.cost
  have pg : Poly W G := ((c _).mul (Y.pow 20)).mul ac
  obtain ⟨C,d,h⟩ := SigncryptionAEPortCost.polynomial n k
  let R := fun a : Args n k => G a+a.S+a.L+a.input.length+a.init.length+∑ j,(a.M j).cost
  have pr : Poly W R := ((((pg.add s).add l).add ip).add ini).add aux
  obtain ⟨K,d',endBound⟩ := ( (c C).mul ((pr.add (c 1)).pow d))
  refine ⟨K,d',?_⟩
  intro a always select
  let b := {a with A:=machine always select a.L a.A}
  have le : width b≤R a := by
    have g := gate n always select a.L a.A
    change (machine always select a.L a.A).cost≤G a at g
    dsimp only [b,width,R];omega
  exact (SigncryptionAEPortCost.bound a.route a.M a.S a.L b.A a.input a.init).trans
    ((h b).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right le 1) d)).trans (endBound a)))
end Foundations.SigncryptionGatedAECost
