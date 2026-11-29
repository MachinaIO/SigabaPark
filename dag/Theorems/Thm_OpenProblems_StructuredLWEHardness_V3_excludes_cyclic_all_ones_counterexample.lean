import Definitions.Def_Open_StructuredLWEHardness_V3

open OpenProblems.StructuredLWEHardness_V3

theorem OpenProblems.StructuredLWEHardness_V3.excludes_cyclic_all_ones_counterexample
    (H : Matrix (Fin 128) (Fin 64) (ZMod 769))
    (hcol : ∀ j : Fin 64, ∑ i : Fin 128, H i j = 0) :
    ¬ isL2DualAttackFree H 1 := by sorry
