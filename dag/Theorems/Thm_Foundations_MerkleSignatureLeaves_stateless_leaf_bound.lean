import Definitions.Def_Foundations_MerkleSignatureLeaves

open Foundations Foundations.MerkleSignatureLeaves Cslib.Probability.PMF


theorem Foundations.MerkleSignatureLeaves.stateless_leaf_bound (q d Q : ℕ) [NeZero q] :
    prob (iid (uniformOfFintype (Fin d → Fin q)) Q) (fun x => ¬Function.Injective x) ≤
      Q.choose 2 / (q:ℝ)^d := by
  sorry
