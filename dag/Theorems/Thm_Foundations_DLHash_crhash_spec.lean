import Definitions.Def_Foundations_DLHash_Post

open SigabaNeo Foundations

theorem Foundations.DLHash.crhash_spec :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (secBits t k : ℕ), P.Valid →
      (2 : ℝ) ^ secBits * ((1 + (P.q : ℝ) / 2 ^ t) * DLHash.factor P secBits (DLHashM.postM P)) ≤
        2 ^ k →
      ∃ u : Submission (CRHash (DLHash.params P secBits)) DLHash.dlRegistry,
        u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [DLHash.dlPremise P k] ∧
        u.N ≤ C * (P.width + t + secBits + 1) ^ d ∧
        Spec (CRHash (DLHash.params P secBits)) DLHash.dlRegistry u := by
  sorry
