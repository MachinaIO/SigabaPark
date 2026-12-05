import Definitions.Def_Foundations_MaskedChainBook

open Cslib Foundations Foundations.MaskedChainPlant Foundations.MerkleDamgard

theorem Foundations.MaskedChainPlant.one_raw_block_padding  : let q : Params := ⟨8,1,2,[false],8⟩
    q.Valid ∧ numBlocks q q.maxLen = 2 ∧
      (let m := List.replicate 8 false
       (blocks q (pad q m)).length = 2 ∧
       1 + Nat.log2 1 ≤ level (blocks q (pad q m)).length) := by sorry
