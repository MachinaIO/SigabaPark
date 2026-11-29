import Definitions.Def_Open_HighSparkGapSVP

open OpenProblems.HighSparkGapSVP

theorem OpenProblems.HighSparkGapSVP.yes_witness_exceeds_spark
    {q N m k : ℕ}
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (w : Fin N → ℤ)
    (hSpark : hasSparkGt H k)
    (hkq : k < q)
    (hw : isNonzeroVec w)
    (hDual : inDualLattice H w) :
    k < l1Norm w := by sorry
