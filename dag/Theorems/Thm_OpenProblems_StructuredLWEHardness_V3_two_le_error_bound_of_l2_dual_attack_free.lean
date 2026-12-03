import Definitions.Def_Open_StructuredLWEHardness_V3

open OpenProblems.StructuredLWEHardness_V3

theorem OpenProblems.StructuredLWEHardness_V3.two_le_error_bound_of_l2_dual_attack_free {q N m Be : ℕ} (hq : 0 < q) (i : Fin N)
    (H : Matrix (Fin N) (Fin m) (ZMod q)) (h : isL2DualAttackFree H Be) : 2 ≤ Be := by sorry
