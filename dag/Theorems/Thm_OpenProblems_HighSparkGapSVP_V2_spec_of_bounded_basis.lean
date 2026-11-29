import Definitions.Def_HighSparkBasisWires

open OpenProblems.HighSparkGapSVP_V2 OpenProblems.HighSparkGraphCompiler
open OpenProblems.HighSparkGraphWires

theorem OpenProblems.HighSparkGapSVP_V2.spec_of_bounded_basis (n c : ℕ) (hn : 0 < n) (src : BoundedBasis n c) :
    let m := src.rankPred+1
    let scale := mixScale m src.coefficientBound src.yesBound
    let τ := radius m src.coefficientBound src.yesBound
    ∃ A : Matrix (Fin m) (Fin m) ℤ, (∀ i j, 0 ≤ A i j ∧ A i j < 256) ∧
      isPolyBitHighSparkSpec n c src.q (m+m) m τ (2*τ) ((m+1)/2)
        (wireCount src.gates m src.scaleBits)
        (fun φ => graphMatrix src.q (perturbed scale A (src.basis φ))) := by sorry
