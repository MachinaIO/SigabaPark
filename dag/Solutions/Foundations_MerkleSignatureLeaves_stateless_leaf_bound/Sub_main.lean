import Definitions.Def_Foundations_MerkleSignatureLeaves

open Foundations Foundations.MerkleSignatureLeaves Cslib.Probability.PMF


theorem solution (q d Q : ℕ) [NeZero q] :
    prob (iid (uniformOfFintype (Fin d → Fin q)) Q) (fun x => ¬Function.Injective x) ≤
      Q.choose 2 / (q:ℝ)^d := by
  exact Foundations.MerkleSignatureLeaves.random_leaf_collision q d Q
