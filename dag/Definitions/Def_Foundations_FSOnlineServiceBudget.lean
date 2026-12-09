import Definitions.Def_Foundations_FSOnlineVerifierRun
import Definitions.Def_Foundations_FSSoundOnlineBudget
import Definitions.Def_Foundations_FSSigningBudget

/-! # Uniform cost of all native calls of the online ROM verifier
The budget counts the dispatcher and allows one call to each terminal and
cache-processing tape per dispatcher step. It uses the actual dispatcher
clock for the serialized table capacity and the public key-independent
challenge width. It excludes the external interactive verifier's work. -/
namespace Foundations.FSOnlineServiceBudget
open Cslib SigabaNeo ROM GlueP GGMHM MerkleBounds FSOnlineTerminalTape Yao.PrepWriter Cascade.PacketRoute
abbrev Args := ROM.Params × Machine 1
def size (i : Args) := i.1.maxInput+i.1.outLen+i.2.cost+1
noncomputable def guest (i : Args) := FSOnlineSound.machine i.1 i.2 (Nat.clog 2 (i.2.time+1))
noncomputable def budget (h : ROM.Params) (A : Machine 1) :=
  let M := guest (h,A)
  let N := M.time
  let room := FSPrefixSpace.room h N
  M.cost + N*((FSGuestCandidate.machine N).cost + (front (8*(N+1))).M.cost +
    (back (8*(N+h.outLen+1))).M.cost + (FSOnlineProbe.machine h.maxInput N room).cost +
    (FSCacheTape.given N room).cost + (FSCacheTape.machine N room h.outLen).cost)
private theorem frontCost (n : ℕ) : (front n).M.cost≤KM*(1000*(n+1))^2 := by
  apply (front n).cost.trans;apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [front,route,frontW,tuple,field,slice,cat,framed,lit];omega
private theorem backCost (n : ℕ) : (back n).M.cost≤KM*(1000*(n+1))^2 := by
  apply (back n).cost.trans;apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [back,route,backW,tuple,field,slice,cat,framed,lit];omega
private theorem price : Poly size (fun i => budget i.1 i.2) := by
  let P := Poly size
  have h : P (fun i => i.1.maxInput) := linear (fun i => by unfold size;omega)
  have l : P (fun i => i.1.outLen) := linear (fun i => by unfold size;omega)
  have driver : P (fun i => (guest i).cost) := ⟨400000,8,fun i => FSSoundOnlineBudget.clock ..⟩
  have N := driver.of_le (f:=fun i => (guest i).time) (fun i => by unfold Machine.cost;omega)
  have room := (h.add l).add (N.mul (((const 4).mul (h.add l)).add (const 11)))
  have space := (const 32).mul (room.add (const 1))
  have scan := ((const 500).mul (N.add (const 1))).mul (space.add (const 1))
  have probe := ((const KM).mul ((scan.add (h.mul (const 4))).pow 2)).of_le
    (fun i => FSOnlineProbe.cost i.1.maxInput (guest i).time (FSPrefixSpace.room i.1 (guest i).time))
  have given := ((const KM).mul (scan.pow 2)).of_le (fun i => FSCacheTape.given_cost (guest i).time (FSPrefixSpace.room i.1 (guest i).time))
  have cache := ((const KM).mul (((((const 400).mul (N.add (const 1))).mul (space.add (const 1))).add ((const 3).mul l)).pow 2)).of_le
    (fun i => FSCacheTape.cost (guest i).time (FSPrefixSpace.room i.1 (guest i).time) i.1.outLen)
  have parse := ((const (KM+6*3^42*65*241)).mul (((const 200).mul (N.add (const 1))).pow 2)).of_le
    (fun i => FSGuestCandidate.cost (guest i).time)
  have f := ((const KM).mul (((const 1000).mul (((const 8).mul (N.add (const 1))).add (const 1))).pow 2)).of_le
    (fun i => frontCost (8*((guest i).time+1)))
  have g := ((const KM).mul (((const 1000).mul (((const 8).mul ((N.add l).add (const 1))).add (const 1))).pow 2)).of_le
    (fun i => backCost (8*((guest i).time+i.1.outLen+1)))
  exact driver.add (N.mul (((((parse.add f).add g).add probe).add given).add cache))
theorem uniform : ∃ C d : ℕ,∀ (h : ROM.Params) (A : Machine 1),
    budget h A≤C*(h.maxInput+h.outLen+A.cost+2)^d := by
  obtain ⟨C,d,le⟩ := price
  exact ⟨C,d,fun h A => le (h,A)⟩
end Foundations.FSOnlineServiceBudget
