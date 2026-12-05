import Definitions.Def_Foundations_Impl_MerkleTree

open SigabaNeo Foundations

theorem Foundations.MerkleTree.extract_spec (q : MerkleTree.Params) (g : List Bool → List Bool)
    (hf : ∀ w : List Bool, (w.length = q.itemLen ∨ w.length = 2 * q.digestLen) →
      (g w).length = q.digestLen)
    (j : ℕ) (x x' : List Bool) (ss ss' : List (List Bool)) (hx : x.length = q.itemLen)
    (hx' : x'.length = q.itemLen) (hne : x ≠ x') (hlen : ss.length = ss'.length)
    (hs : ∀ s ∈ ss, s.length = q.digestLen) (hs' : ∀ s ∈ ss', s.length = q.digestLen)
    (hroot : MerkleTree.climb g j 0 (g x) ss = MerkleTree.climb g j 0 (g x') ss') :
    ∃ u v : List Bool, MerkleTree.extract g j x x' ss ss' = some (u, v) ∧ u ≠ v ∧
      (u.length = q.itemLen ∨ u.length = 2 * q.digestLen) ∧
      (v.length = q.itemLen ∨ v.length = 2 * q.digestLen) ∧ g u = g v := by
  sorry
