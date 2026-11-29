import Definitions.Def_WE_NPAtlas

open AdvancedEncryption.WE.NPAtlas

theorem AdvancedEncryption.WE.NPAtlas.mq_linearization_false_witness :
    ∃ X : Matrix (Fin 2) (Fin 2) (ZMod 3),
      X 0 0 = 1 ∧
      quadEval !![(1 : ZMod 3), 0; 0, 1] X = 0 ∧
      ∀ x : Fin 2 → ZMod 3,
        ¬ (rankOneMatrix x 0 0 = 1 ∧
           quadEval !![(1 : ZMod 3), 0; 0, 1] (rankOneMatrix x) = 0) := by sorry
