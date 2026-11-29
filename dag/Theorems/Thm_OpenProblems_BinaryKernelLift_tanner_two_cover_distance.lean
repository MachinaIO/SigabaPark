import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

theorem OpenProblems.BinaryKernelLift.tanner_two_cover_distance {m n D : ℕ}
    (A B : Matrix (Fin m) (Fin n) (ZMod 2))
    (base : ∀ x : Fin n → ZMod 2, x ≠ 0 → (A+B).mulVec x = 0 → D ≤ hammingWeightModQ x)
    (v : Fin (n+n) → ZMod 2) (hv : v ≠ 0)
    (checks : ((Matrix.fromBlocks A B B A).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).mulVec v = 0) :
    D ≤ hammingWeightModQ v := by sorry
