import Definitions.Def_Foundations_SubsetSumJobs

open Foundations SigabaNeo SigabaNeo.Lattices.Algo Cslib SubsetSumProjection SubsetSumJobs

theorem Foundations.SubsetSumGenerator.parity_query_machine {q n : ℕ} [NeZero q] (w : ℕ) (hw : 2*q ≤ 2^w) (v : Instance n q)
    (rs : List (BitString n)) (g : ℕ) (z : ZMod q) :
    let fields := fun x : Instance n q => x.2 :: List.ofFn x.1
    let ds := rs.map (fun r => (g*z) :: List.ofFn (shift r z))
    (SubsetSumJobs.machine w (n+1) ds).run (words w (fields v)) =
      PMF.pure (encodeTuple (rs.map (fun r => words w (fields (challenge r g v z))))) ∧
    (SubsetSumJobs.machine w (n+1) ds).cost ≤ SubsetSumJobs.budget w (n+1) ds := by
  sorry
