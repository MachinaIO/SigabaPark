import Definitions.Def_Foundations_FSPhysicalFork

/-! # Uniform compiled cost of both ROM signature fork passes
The bound charges both invocations of the supplied machine, both fresh challenge
vectors, saved state, exact splice, and final acceptance tests. Its constants are
independent of the guest machine, public input length, vector size and challenge width. -/
namespace Foundations.FSPhysicalForkCost
open SigabaNeo GGMHM FSPhysicalFork MerkleBounds
structure Args where
  n : ℕ
  r : ℕ
  bits : ℕ
  guest : Machine
def size (a : Args) := a.n+a.r+a.bits+a.guest.cost
private theorem price : Poly size (fun a => (machine a.n a.r a.bits a.guest).cost) := by
  let P := Poly size
  have n : P Args.n := linear (fun a => by unfold size;omega)
  have r : P Args.r := linear (fun a => by unfold size;omega)
  have l : P Args.bits := linear (fun a => by unfold size;omega)
  have m : P (fun a => a.guest.cost) := linear (fun a => by unfold size;omega)
  have t := m.of_le (fun a => a.guest.time_le_cost)
  have width := (const 128).mul (((n.add (r.mul l)).add t).add (const 1))
  have init := ((const KM).mul (((const 1000).mul ((n.add (r.mul l)).add (const 1))).pow 2)).of_le
    (fun a => FSForkStart.cost a.n (a.r*a.bits))
  have carry := ((((const 4).mul width).add (const 15921400)).mul m).of_le
    (fun a => Carry.cost_onFirst_le a.guest (room a.n a.r a.bits a.guest))
  obtain ⟨C,d,F⟩ := FSPacketBudgets.forkCost
  have control := ((const C).mul ((((r.add l).add width).add (const 1)).pow d)).of_le
    (fun a => (FSForkController.machine a.r a.bits (room a.n a.r a.bits a.guest)).cost.trans (F _ _ _))
  have tail := ((const KM).mul (((const 2000).mul (width.add (const 1))).pow 2)).of_le
    (fun a => FSForkEnd.cost (room a.n a.r a.bits a.guest))
  have seq (M N : Args → Machine) (hm : P (fun a => (M a).cost)) (hn : P (fun a => (N a).cost)) :
      P (fun a => ((M a).andThenLin (N a)).cost) := (((const 500000).mul hm).mul hn).of_le (fun a => Machine.cost_andThenLin_le_mul ..)
  exact seq _ _ init (seq _ _ carry (seq _ _ control (seq _ _ carry tail)))
theorem uniform : ∃ C d : ℕ,∀ (n r ℓ : ℕ) (M : Machine),
    (machine n r ℓ M).cost≤C*(n+r+ℓ+M.cost+1)^d := by
  obtain ⟨C,d,H⟩ := price
  exact ⟨C,d,fun n r ℓ M => H ⟨n,r,ℓ,M⟩⟩
end Foundations.FSPhysicalForkCost
