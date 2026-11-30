import Definitions.Def_Foundations_BatchMembership

open Foundations Foundations.BatchMembership

theorem Foundations.BatchMembership.size (g : List Bool → List Bool) (a t h : ℕ)
    (T : List (List Bool)) (mask : List Bool) (hm : mask.length = 2^h)
    (ht : T.length = 2^h) (hx : ∀ x ∈ T, x.length = a)
    (hf : ∀ w : List Bool, (w.length = a ∨ w.length = 2*t) → (g w).length = t)
    (hp : 0 < mask.count true) :
    let ds := witness g h T mask
    let r : ℝ := mask.count true
    readWitness g h T mask ds = some (MerkleTree.root g h T, []) ∧
      ds.flatten.length = ds.length * t ∧
      (ds.length : ℝ) ≤ r * (Real.log ((2:ℝ)^h / r) / Real.log 2) := by
  sorry
