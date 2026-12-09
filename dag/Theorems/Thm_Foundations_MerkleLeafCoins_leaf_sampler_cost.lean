import Definitions.Def_Foundations_MerkleLeafCoins

open Foundations Foundations.MerkleLeafCoins SigabaNeo

theorem Foundations.MerkleLeafCoins.leaf_sampler_cost (w d : ℕ) : (machine w d).cost≤GGMHM.KM*(3*(d*w)+2)^2 := by
  sorry
