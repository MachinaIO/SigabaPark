import Definitions.Def_Foundations_MaskedChainBook

open Cslib Foundations Foundations.MaskedChainPlant Foundations.MerkleDamgard

theorem solution  : let q : Params := ⟨8,1,2,[false],8⟩
    q.Valid ∧ numBlocks q q.maxLen = 2 ∧
      (let m := List.replicate 8 false
       (blocks q (pad q m)).length = 2 ∧
       1 + Nat.log2 1 ≤ level (blocks q (pad q m)).length) := by
  dsimp only
  refine ⟨by unfold Params.Valid; decide,by decide,by decide,?_⟩
  change 1 ≤ (2:ℕ).factorization 2
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 2 ≠ 0)).mp (by decide)
