import Definitions.Def_Foundations_BLSAggregateDriver
import Definitions.Def_Foundations_BLSNativeCost
/-! Uniform overhead for the physical fetch, fuel, installation, and extraction envelopes. -/
namespace Foundations.BLSAggregateEnvelopeCost
open SigabaNeo Cslib ShamirRoot MerkleBounds Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter BLSRouteCost
variable {ι : Type} {z : ι → ℕ}
theorem toCost {a : ι → Stage} (ha : Poly z (fun i => (a i).bound)) :
    Poly z (fun i => (a i).M.cost) := ha.of_le fun i => (a i).cost
theorem setup {g : ι → ℕ} {m : ι → Machine} (hg : Poly z g) (hm : Poly z (fun i => (m i).cost)) :
    Poly z (fun i => (BLSAccess.setup (g i) (m i)).cost) := by
  have ht := hm.of_le (fun i => (m i).time_le_cost)
  let wr := fun i : ι => BLSAccess.wrapWriter (g i) (m i).time
  have hw : Poly z (fun i => (wr i).bound) := by
    simp only [wr,BLSAccess.wrapWriter,tuple,cat,framed,lit,slice,List.length_replicate,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have hc := ((const (2^0+1)).mul hw).of_le (fun i => (wr i).count 0)
  have hp := ((const (GGMHM.KM+6*3^42*65*241)).mul (((ht.add hc).add (const 2)).pow 2)).of_le
    (fun i => GlueP.cost_boundedM_le _ ((wr i).lf 0) (m i).time)
  exact (((const 500000).mul hm).mul hp).of_le (fun i => Machine.cost_andThenLin_le_mul ..)
theorem fetch : Controlled z (fun _ b => BLSAggregateAccess.fetch b) :=
  chainP openState (chainP fetchArgs (firstP BLSAggregateAccess.readInput_bound))
structure Args where
  pop : Bool
  A : Machine (BLSAggregateHost.ops pop)
  B : ℕ
  read : ℕ
  cap : ℕ
  install : Machine
  finish : Machine
  port : Fin (BLSAggregateHost.ops pop) → Machine
def size (i : Args) := i.A.cost+i.B+i.read+i.cap+i.install.cost+i.finish.cost+∑ o,(i.port o).cost
abbrev P := Poly size
noncomputable def ports (i : Args) : Fin (BLSAggregateHost.ops i.pop+1) → Machine :=
  Fin.lastCases (BLSAggregateAccess.fetch i.B).M (fun o => (BLSFuelMachine.wrap i.B (i.port o)).M)
noncomputable def driver (i : Args) : BLSClosedDriver.Arg :=
  ⟨_,BLSClosedAggregate.few i.pop,⟨BLSAccess.setup i.A.time i.install,ports i,(BLSAccess.finish i.B i.finish).M,
    i.read,i.cap,∑ o,(ports i o).time⟩,i.A⟩
def portIdx (p : Bool) (j : ℕ) : Fin (BLSAggregateHost.ops p) := ⟨j % _,Nat.mod_lt _ (by cases p <;> decide)⟩
theorem sumPorts (p : Bool) (f : Fin (BLSAggregateHost.ops p) → ℕ) :
    ∑ o,f o ≤ f (portIdx p 0)+f (portIdx p 1)+f (portIdx p 2) := by
  cases p
  · change Fin 2 → ℕ at f
    change (∑ j : Fin 2,f j) ≤ f 0+f 1+f 0
    rw [Fin.sum_univ_two]
    omega
  · change Fin 3 → ℕ at f
    change (∑ j : Fin 3,f j) ≤ f 0+f 1+f 2
    rw [Fin.sum_univ_three]
theorem components : P (fun i => BLSClosedDriver.size (driver i)) := by
  have A : P (fun i => i.A.cost) := linear (by intro i;unfold size;omega)
  have B : P Args.B := linear (by intro i;unfold size;omega)
  have R : P Args.read := linear (by intro i;unfold size;omega)
  have C : P Args.cap := linear (by intro i;unfold size;omega)
  have U : P (fun i => i.install.cost) := linear (by intro i;unfold size;omega)
  have F : P (fun i => i.finish.cost) := linear (by intro i;unfold size;omega)
  have clk : P (fun i => i.A.time) := A.of_le fun i => Nat.le_add_right ..
  have install := setup clk U
  have finish := toCost (exitStage F Args.B B)
  have fetchCost := toCost (fetch Args.B B)
  let idx (i : Args) (j : ℕ) : Fin (BLSAggregateHost.ops i.pop) := portIdx i.pop j
  have H (j : ℕ) : P (fun i => (i.port (idx i j)).cost) := by
    apply linear
    intro i
    have h := Finset.single_le_sum (f:=fun o => (i.port o).cost) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (idx i j))
    unfold size
    omega
  have wr (j : ℕ) := toCost (wrap (H j) Args.B B)
  have bound : P (fun i => ∑ o,(ports i o).cost) :=
    ((((wr 0).add (wr 1)).add (wr 2)).add fetchCost).of_le fun i => by
      rw [Fin.sum_univ_castSucc]
      simp only [ports,Fin.lastCases_last,Fin.lastCases_castSucc]
      exact Nat.add_le_add_right (sumPorts i.pop (fun o => (BLSFuelMachine.wrap i.B (i.port o)).M.cost)) _
  have clocks := bound.of_le (fun i => Finset.sum_le_sum (fun o _ => (ports i o).time_le_cost))
  exact ((((((A.add install).add finish).add R).add C).add clocks).add bound)
theorem total : ∃ K d : ℕ, ∀ i : Args, (BLSClosedDriver.machine (driver i).stages i.A).cost ≤ K*(size i+1)^d := by
  obtain ⟨k,d,h⟩ := BLSClosedDriver.total
  exact ((const k).mul ((components.add (const 1)).pow d)).of_le fun i => h (driver i)
end Foundations.BLSAggregateEnvelopeCost
