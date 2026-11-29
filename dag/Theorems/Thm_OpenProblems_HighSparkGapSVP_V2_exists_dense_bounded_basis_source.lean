import Definitions.Def_HighSparkBasisWires

open OpenProblems.HighSparkGapSVP_V2 OpenProblems.HighSparkGraphCompiler
open OpenProblems.HighSparkGraphWires

theorem OpenProblems.HighSparkGapSVP_V2.exists_dense_bounded_basis_source (n c : ℕ) (hn : 4 ≤ n) (hc : n ≤ c)
    (hdense : (n+c+1)^2 < 2^n) : Nonempty (BoundedBasis n c) := by sorry
