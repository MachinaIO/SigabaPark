import Definitions.Def_Foundations_OkamotoPrivateHost

namespace Foundations.OkamotoPrivateHost
open SigabaNeo Cslib ShamirRoot MerkleBounds SigmaOrRawClockRules
def size (i : Config) := i.A.cost+i.U+i.S+i.L+∑ j,(i.ports j).cost
private theorem portSum (H : Fin 5 → Machine) (F : Machine) :
    (∑ j : Fin 6,(Fin.lastCases (motive:=fun _ => Machine) F H j).cost)=(∑ j,(H j).cost)+F.cost :=
  (Fin.sum_univ_castSucc (fun j : Fin (5+1) => (Fin.lastCases (motive:=fun _ => Machine) F H j).cost)).trans (by simp only [Fin.lastCases_castSucc,Fin.lastCases_last])
theorem uniform : ∃ K d : ℕ,∀ i : Config,(machine i).cost≤K*(size i+1)^d := by
  have a : Poly size (fun i => i.A.cost) := linear (fun i => by unfold size;omega)
  have u : Poly size Config.U := linear (fun i => by unfold size;omega)
  have s : Poly size Config.S := linear (fun i => by unfold size;omega)
  have l : Poly size Config.L := linear (fun i => by unfold size;omega)
  have ports : Poly size (fun i => ∑ j,(i.ports j).cost) := linear (fun i => by unfold size;omega)
  have f : Poly size (fun i => QFetchU.factor 5 0 i.U) := by
    unfold QFetchU.factor;with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have source : Poly size (fun i => (fetcher i).cost) := (f.mul a).of_le (fun i => QFetchU.machine_cost [] i.U i.A)
  have tm : Poly size (fun i => (fetcher i).time) := source.of_le (fun i => Nat.le_add_right ..)
  have n : Poly size budget := ((MerkleBounds.const 2).mul (tm.add s)).add (MerkleBounds.const 2)
  have pub := substitute (z:=size) (sz:=id) (fun n => (OkamotoPrivateFetch.machine n).cost) budget OkamotoPrivateFetch.uniform n
  let item := fun i : Config => OkamotoSixPortCost.Args.mk (config i) (fetcher i) (by exact Nat.le_refl 6) (Fin.last 5)
  have all : Poly size (fun i => OkamotoSixPortCost.size (item i)) := by
    apply ((source.add s).add (l.add u) |>.add (ports.add pub)).of_le
    intro i
    simp only [OkamotoSixPortCost.size,item,config]
    exact le_of_eq (congrArg (fun k => (fetcher i).cost+i.S+(i.L+i.U)+k) (portSum i.ports (OkamotoPrivateFetch.machine (budget i))))
  exact substitute (z:=size) (sz:=OkamotoSixPortCost.size) (fun a => (BLSInline.machine a.c a.A).cost) item OkamotoSixPortCost.uniform all
end Foundations.OkamotoPrivateHost
