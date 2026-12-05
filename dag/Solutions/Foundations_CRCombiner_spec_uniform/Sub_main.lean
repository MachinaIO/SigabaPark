import Definitions.Def_Foundations_Impl_CRCombiner

open SigabaNeo Foundations CRCombiner

theorem solution (R : Registry) (a key L d e src tgt : ℕ)
    (F : Component a key L d) (G : Component a key L e)
    (h : (CRHash.CollisionResistant (params src L d) (impl F src) ∧
          2^tgt * factor (header src L d) (header tgt L (d+e)) key ≤ 2^src) ∨
         (CRHash.CollisionResistant (params src L e) (impl G src) ∧
          2^tgt * factor (header src L e) (header tgt L (d+e)) key ≤ 2^src)) :
    Spec (CRHash (params tgt L (d+e))) R (submission (pair F G) tgt R) := by
  constructor
  · intro (i : Fin 2) _
    change (if i = 0 then CRHash.WellDefined _ (impl (pair F G) tgt)
      else CRHash.CollisionResistant _ (impl (pair F G) tgt))
    split
    · exact wellDefined _ _
    · rcases h with ⟨hF,hb⟩ | ⟨hG,hb⟩
      · exact secure_of_projection F (pair F G) src tgt hF (pair_left F G) hb
      · exact secure_of_projection G (pair F G) src tgt hG (pair_right F G) hb
  · exact cost_le (pair F G) tgt
