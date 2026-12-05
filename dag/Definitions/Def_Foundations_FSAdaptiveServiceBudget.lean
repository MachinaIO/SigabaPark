import Definitions.Def_Foundations_FSAdaptiveSimService
import Definitions.Def_Foundations_FSSigningBudget

/-! # Uniform cost of the checked adaptive ROM proof service
The fixed polynomial charges the relation checker and local proof machine,
the two carried calls, and every serialization and selection stage. Its
constants precede the public buffer bound and both component machines. -/
namespace Foundations.FSAdaptiveServiceBudget
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP ElGamalM GGMHM MerkleBounds
open FSAdaptiveSimService Cascade.PacketRoute Yao.PrepWriter
structure Args where
  checker : Machine
  prover : Machine
  n : ℕ
def size (a : Args) := a.checker.cost+a.prover.cost+a.n
private theorem preCost (n : ℕ) : (route (room n) [1,2] (prepare n)).M.cost≤KM*(10000*(room n+1))^2 := by
  apply (route ..).cost.trans;apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [room,route,prepare,tuple,field,slice,cat,framed,lit];omega
private theorem swapCost (N : ℕ) : (route N [1,2,3] (FSAdaptiveSimService.swap N)).M.cost≤KM*(10000*(N+1))^2 := by
  apply (route ..).cost.trans;apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [route,FSAdaptiveSimService.swap,tuple,field,slice,cat,framed,lit];omega
private theorem chooseCost (N : ℕ) : (route N [1,2,3] (FSAdaptiveSimService.choose N)).M.cost≤KM*(10000*(N+1))^2 := by
  apply (route ..).cost.trans;apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [route,FSAdaptiveSimService.choose,test,field,slice];omega
private theorem price : Poly size (fun a => (FSAdaptiveSimService.machine a.checker a.prover a.n).cost) := by
  let P := Poly size
  have c : P (fun a => a.checker.cost) := linear (fun a => by unfold size;omega)
  have m : P (fun a => a.prover.cost) := linear (fun a => by unfold size;omega)
  have n : P Args.n := linear (fun a => by unfold size;omega)
  have N := (const 32).mul (n.add (const 1))
  have gate := (const KM).mul (((const 10000).mul (N.add (const 1))).pow 2)
  have fc := ((const 4).mul N).add (const 15921400)
  have a := gate.of_le (fun i => preCost i.n)
  have b := (fc.mul c).of_le (fun i => Carry.cost_onFirst_le i.checker (room i.n))
  have d := gate.of_le (fun i => swapCost (room i.n))
  have e := (fc.mul m).of_le (fun i => Carry.cost_onFirst_le i.prover (room i.n))
  have f := gate.of_le (fun i => chooseCost (room i.n))
  have chain (A B : Args → Machine) (x : P (fun i => (A i).cost)) (y : P (fun i => (B i).cost)) :
      P (fun i => ((A i).andThenLin (B i)).cost) := (((const 500000).mul x).mul y).of_le (fun i => Machine.cost_andThenLin_le_mul ..)
  exact chain _ _ a (chain _ _ b (chain _ _ d (chain _ _ e f)))
theorem uniform : ∃ C d : ℕ,∀ (checker prover : Machine) (n : ℕ),
    (FSAdaptiveSimService.machine checker prover n).cost≤C*(checker.cost+prover.cost+n+1)^d := by
  obtain ⟨C,d,bound⟩ := price
  exact ⟨C,d,fun checker prover n => bound ⟨checker,prover,n⟩⟩
end Foundations.FSAdaptiveServiceBudget
