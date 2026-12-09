import Definitions.Def_Foundations_IDWholeCost
/-! # Selecting the common tape block for a finite handler family
The carrier is selected by an explicit linear scan of available machines.
Its cost is charged to the sum of the supplied machine costs. -/
namespace Foundations.IDCarrier
open SigabaNeo
def scan (d : Machine) : List Machine → Machine
  | [] => d
  | p::ps => let rest := scan d ps; if p.tapes≤rest.tapes then rest else p
theorem holds (d : Machine) (ps : List Machine) : d.tapes≤(scan d ps).tapes ∧
    (∀ p∈ps,p.tapes≤(scan d ps).tapes) ∧ (scan d ps).cost≤d.cost+(ps.map Machine.cost).sum := by
  induction ps with
  | nil => simp [scan]
  | cons p ps ih =>
    obtain ⟨base,all,fee⟩ := ih
    simp only [scan,List.map_cons,List.sum_cons]
    split
    next yes =>
      refine ⟨base,?_,by omega⟩
      intro v hv;rcases List.mem_cons.mp hv with e|e
      · simpa [e] using yes
      · exact all v e
    next no =>
      refine ⟨by omega,?_,by omega⟩
      intro v hv;rcases List.mem_cons.mp hv with e|e
      · simp [e]
      · exact (all v e).trans (by omega)
def all {n : ℕ} (pre post : Fin n → Machine) := List.ofFn pre++List.ofFn post
theorem preFit {n : ℕ} (D : Machine) (pre post : Fin n → Machine) (j : Fin n) :
    (pre j).tapes≤(scan D (all pre post)).tapes :=
  (holds ..).2.1 _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
theorem postFit {n : ℕ} (D : Machine) (pre post : Fin n → Machine) (j : Fin n) :
    (post j).tapes≤(scan D (all pre post)).tapes :=
  (holds ..).2.1 _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
end Foundations.IDCarrier
