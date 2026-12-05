import Definitions.Def_Foundations_SigmaReplayFrozenCost

/-! Pad or truncate every backend output to a public bit width. The queue
can therefore process malformed requests while preserving valid executions. -/
namespace Foundations.SigmaReplayFixedWidth
open SigabaNeo SigabaNeo.Tape Cslib RSAHashWires
def wiresAt (w : ℕ) : List Wire := (List.range w).map Sum.inr
def norm (w : ℕ) (x : List Bool) := (wiresAt w).map (read x)
noncomputable def backend (w : ℕ) (E : Machine) := E.andThenLin (machine E.time (wiresAt w))
theorem size (w : ℕ) (x : List Bool) : (norm w x).length=w := by simp [norm,wiresAt]
theorem fixed (w : ℕ) (x : List Bool) (h : x.length=w) : norm w x=x := by
  apply List.ext_getElem <;> simp [size,h]
  intro i hi
  have inside : i<x.length := by omega
  simp [norm,wiresAt,RSAHashWires.read,hd,List.head?_drop,List.getElem?_eq_getElem inside]
theorem run (w : ℕ) (E : Machine) (x : List Bool) : (backend w E).run x=(E.run x).map (norm w) := by
  rw [backend,Machine.run_andThenLin,←PMF.bind_pure_comp]
  apply RSATDF.MachAssembly.bind_congr_support
  intro y hy
  exact run_machine _ _ _ (ElGamalM.length_le_time_of_mem _ _ _ hy)
theorem width (w : ℕ) (E : Machine) (x y : List Bool) (hy : y∈((backend w E).run x).support) : y.length=w := by
  rw [run,PMF.mem_support_map_iff] at hy;obtain ⟨_,_,rfl⟩ := hy;exact size ..
def Aligned (F : Machine) (w : ℕ) : Prop := ∀ (x y : List Bool), y∈(F.run x).support → y.length=w
theorem normalized (w : ℕ) (E : Machine) : Aligned (backend w E) w := width w E
theorem idem (w : ℕ) (E : Machine) (x : List Bool) (good : ∀ y∈(E.run x).support,y.length=w) :
    (backend w E).run x=E.run x := by
  rw [run,←PMF.map_id (E.run x)]
  conv_lhs => rw [PMF.map_id]
  exact Probability.PMF.map_congr_on_support _ _ _ (fun y hy => fixed _ _ (good y hy))
theorem uniform : ∃ K d : ℕ,∀ w (E : Machine),(backend w E).cost≤K*(w+E.cost+1)^d := by
  let z := fun x : ℕ × Machine => x.1+x.2.cost
  have w : MerkleBounds.Poly z Prod.fst := MerkleBounds.linear (by intro x;dsimp [z];omega)
  have e : MerkleBounds.Poly z (fun x => x.2.cost) := MerkleBounds.linear (by intro x;dsimp [z];omega)
  have t := e.of_le (fun x => x.2.time_le_cost)
  have wire := (GQCost.wire t w).of_le (fun x => cost x.2.time (wiresAt x.1) x.1 (by simp [wiresAt]))
  have poly := (((MerkleBounds.const 500000).mul e).mul wire).of_le
    (fun x => Machine.cost_andThenLin_le_mul x.2 (machine x.2.time (wiresAt x.1)))
  obtain ⟨K,d,H⟩ := poly
  exact ⟨K,d,fun w E => H (w,E)⟩
end Foundations.SigmaReplayFixedWidth
