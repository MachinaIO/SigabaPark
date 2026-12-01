import Definitions.Def_Foundations_FDHNativeInversion
import Definitions.Def_Foundations_FDHRuntimeCost

/-! # Parameter-uniform total cost of the generic TDP inverter -/
namespace Foundations.FDHNativeInversion
open SigabaNeo Cslib ROM MerkleBounds
def width (a : Config) := a.A.cost+(a.t.machine TDF.Alg.keyGen).cost+(a.t.machine TDF.Alg.eval).cost+
  (Signature.paramsWord a.p).length+(TDF.paramsWord a.tp).length+a.h.maxInput+a.h.outLen
abbrev Cost := Poly width
local macro "polycost" : tactic => `(tactic| repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow)
theorem uniform : ∃ K d : ℕ,∀ a,(machine a).cost≤K*(width a+1)^d := by
  change Cost _
  have A : Cost (fun a => a.A.cost) := linear (by intro a;dsimp [width];omega)
  have gen : Cost (fun a => (a.t.machine TDF.Alg.keyGen).cost) := linear (by intro a;dsimp [width];omega)
  have gt := gen.of_le (fun a => (a.t.machine TDF.Alg.keyGen).time_le_cost)
  have ev : Cost (fun a => (a.t.machine TDF.Alg.eval).cost) := linear (by intro a;dsimp [width];omega)
  have sp : Cost (fun a => (Signature.paramsWord a.p).length) := linear (by intro a;dsimp [width];omega)
  have tp : Cost (fun a => (TDF.paramsWord a.tp).length) := linear (by intro a;dsimp [width];omega)
  have hi : Cost (fun a => a.h.maxInput) := linear (by intro a;dsimp [width];omega)
  have ho : Cost (fun a => a.h.outLen) := linear (by intro a;dsimp [width];omega)
  have t := A.of_le (fun a => (show a.A.time≤a.A.cost by unfold Machine.cost;omega))
  have n : Cost N := t.add (const 1)
  have j : Cost (fun a => a.j.val) := t.of_le (fun a => Nat.le_of_lt_succ a.j.isLt)
  have u : Cost U := by unfold U;polycost
  have s : Cost S := by unfold S FDHPortSpace.cap ROMKDF.CacheEncoding.entryCap;polycost
  have fc : Cost (fun a => QFetchU.factor 2 0 (U a)) := by
    unfold QFetchU.factor;polycost
  have driver := (fc.mul A).of_le (fun a => QFetchU.machine_cost [] (U a) a.A)
  have dt := driver.of_le (fun a => (show (QFetchU.machine [] (U a) a.A).time≤(QFetchU.machine [] (U a) a.A).cost by unfold Machine.cost;omega))
  have b : Cost bound := by unfold bound;polycost
  have asWidth (op : Fin 2) : Cost (fun a => FDHCompiledCache.width (localArgs a op)) := by
    change Cost (fun a => bound a+N a+a.h.maxInput+a.h.outLen+(TDF.paramsWord a.tp).length+(a.t.machine TDF.Alg.eval).cost)
    polycost
  have pc (op : Fin 3) : Cost (fun a => (ports a op).cost) := by
    refine Fin.lastCases ?_ (fun i => ?_) op
    · obtain ⟨C,e,l⟩ := FDHRuntimeWires.fetchWire.cost
      exact ((const C).mul ((b.add (const 1)).pow e)).of_le (fun a => (FDHRuntimeWires.fetchWire.gate _).cost.trans (l _))
    · obtain ⟨C,e,l⟩ := FDHBoundedPort.uniform
      exact ((const C).mul (((asWidth i).add (const 1)).pow e)).of_le (fun a => by simpa only [ports,Fin.lastCases_castSucc] using l (localArgs a i))
  have total : Cost (fun a => ∑ op,(ports a op).cost) := by
    simp only [Fin.sum_univ_three];exact ((pc 0).add (pc 1)).add (pc 2)
  have l : Cost limit := total.of_le (fun a => Finset.sum_le_sum (fun op _ => (ports a op).time_le_cost))
  have ib : Cost installBound := by unfold installBound;polycost
  obtain ⟨C,e,z⟩ := FDHPortInstall.uniform
  have i := ((const C).mul (((((sp.add j).add n).add ib).add (const 1)).pow e)).of_le
    (fun a => z (Signature.paramsWord a.p) a.j (N a) (installBound a))
  obtain ⟨D,k,m⟩ := FDHRuntimeCost.uniform
  let args := fun a : Config => FDHRuntimeCost.Args.mk a.A (ports a) (init a) (U a) (S a) (limit a)
  have aw : Cost (fun a => FDHRuntimeCost.width (args a)) := ((((A.add i).add u).add s).add l).add total
  exact ((const D).mul ((aw.add (const 1)).pow k)).of_le (fun a => m (args a))
end Foundations.FDHNativeInversion
