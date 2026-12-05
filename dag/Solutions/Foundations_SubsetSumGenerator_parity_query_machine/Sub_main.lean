import Definitions.Def_Foundations_SubsetSumJobs

open Foundations SigabaNeo SigabaNeo.Lattices.Algo Cslib SubsetSumProjection SubsetSumJobs

theorem solution {q n : ℕ} [NeZero q] (w : ℕ) (hw : 2*q ≤ 2^w) (v : Instance n q)
    (rs : List (BitString n)) (g : ℕ) (z : ZMod q) :
    let fields := fun x : Instance n q => x.2 :: List.ofFn x.1
    let ds := rs.map (fun r => (g*z) :: List.ofFn (shift r z))
    (SubsetSumJobs.machine w (n+1) ds).run (words w (fields v)) =
      PMF.pure (encodeTuple (rs.map (fun r => words w (fields (challenge r g v z))))) ∧
    (SubsetSumJobs.machine w (n+1) ds).cost ≤ SubsetSumJobs.budget w (n+1) ds := by
  intro fields ds
  refine ⟨?_,SubsetSumJobs.cost ..⟩
  have h := SubsetSumJobs.law w hw (fields v) ds (by
    intro d hd
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hd
    simp [fields])
  have hz (r : BitString n) : List.zipWith (·+·) (List.ofFn v.1) (List.ofFn (shift r z)) = List.ofFn (v.1+shift r z) := by
    apply List.ext_getElem <;> simp [Pi.add_apply]
  simpa [fields,ds,translated,List.map_map,Function.comp_def,challenge,hz] using h
