import Definitions.Def_Foundations_OAEPSnapshotCost
import Definitions.Def_Foundations_ROMKDFSlotTape

/-! # Native selection of a binding from a single adaptive execution -/
namespace Foundations.OAEPSnapshotSlot
open Cslib SigabaNeo GGM GGMHM ROM ROMKDF CacheEncoding Cascade.RedLookup

def rows (s : ROM.State) := (entries s).map encE
noncomputable def machine (h : ROM.Params) (A : Machine 1) (j : ℕ) :=
  SlotTape.single (OAEPSnapshotMachine.machine h A) j

theorem law (h : ROM.Params) (A : Machine 1) (j : ℕ) (x : Word) :
    (machine h A j).run x = (A.runWith (fun q => ROM.hash h true q.2) x empty).map
      (fun z => (rows z.2).getD j []) := by
  rw [machine,SlotTape.single, Machine.run_andThenLin,OAEPSnapshotMachine.law,PMF.bind_map,PMF.map]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  apply SlotTape.law
  apply ElGamalM.length_le_time_of_mem (OAEPSnapshotMachine.machine h A) x
  rw [OAEPSnapshotMachine.law]
  exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩

theorem uniform : ∃ K d : ℕ, ∀ (h : ROM.Params) (A : Machine 1) (j : ℕ), j≤A.time →
    (machine h A j).cost ≤ K*(1+h.maxInput+h.outLen+A.cost)^d := by
  obtain ⟨C,e,hc⟩ := OAEPSnapshotCost.uniform
  refine ⟨(500000*GGMHM.KM*24^2)*(C+2)^5,(e+1)*5,?_⟩
  intro h A j hj
  let X := 1+h.maxInput+h.outLen+A.cost
  have one : 1≤X := by dsimp [X];omega
  have up := Nat.pow_le_pow_right one (Nat.le_succ e)
  have lin : X≤X^(e+1) := Nat.le_self_pow (by omega) _
  have jj : j≤A.cost := by unfold Machine.cost;omega
  have jj' : j≤X := by dsimp [X];omega
  have mc : (OAEPSnapshotMachine.machine h A).cost ≤ C*X^(e+1) := (hc h A).trans (Nat.mul_le_mul_left C up)
  have tot : 1+(OAEPSnapshotMachine.machine h A).cost+j ≤ (C+2)*X^(e+1) := by
    rw [Nat.add_mul];omega
  apply (SlotTape.single_cost ..).trans
  calc _ ≤ (500000*GGMHM.KM*24^2)*((C+2)*X^(e+1))^5 := by gcongr
       _ = _ := by change _ = _ * X^((e+1)*5);rw [mul_pow,pow_mul];ring
end Foundations.OAEPSnapshotSlot
