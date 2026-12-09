import Definitions.Def_Foundations_Impl_CRCombiner

open SigabaNeo Foundations CRCombiner

theorem Foundations.CRCombiner.spec_uniform (R : Registry) (a key L d e src tgt : ℕ)
    (F : Component a key L d) (G : Component a key L e)
    (h : (CRHash.CollisionResistant (params src L d) (impl F src) ∧
          2^tgt * factor (header src L d) (header tgt L (d+e)) key ≤ 2^src) ∨
         (CRHash.CollisionResistant (params src L e) (impl G src) ∧
          2^tgt * factor (header src L e) (header tgt L (d+e)) key ≤ 2^src)) :
    Spec (CRHash (params tgt L (d+e))) R (submission (pair F G) tgt R) := by
  sorry
