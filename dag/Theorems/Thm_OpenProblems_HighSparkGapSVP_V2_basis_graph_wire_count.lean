import Definitions.Def_HighSparkBasisWires

open OpenProblems.HighSparkGapSVP_V2 OpenProblems.HighSparkGraphCompiler
open OpenProblems.HighSparkGraphWires

theorem OpenProblems.HighSparkGapSVP_V2.basis_graph_wire_count {n c q m s scale L : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (B : ThreeCNF n c → Matrix (Fin m) (Fin m) ℤ)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j < 256)
    (hscale : scale % q < 2^L)
    (src : isSmallConstCircuitReduction s (fun φ => modTransform q (B φ))) :
    isSmallConstCircuitReduction (s+256+2*L+(m*m)*(2*m+2))
      (fun φ => graphMatrix q (perturbed scale A (B φ))) := by sorry
