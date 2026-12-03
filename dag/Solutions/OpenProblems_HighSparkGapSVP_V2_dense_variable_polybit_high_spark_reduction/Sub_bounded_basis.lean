import Theorems.Thm_OpenProblems_HighSparkGapSVP_V2_spec_of_bounded_basis
import Theorems.Thm_OpenProblems_HighSparkGapSVP_V2_exists_dense_bounded_basis_source

open OpenProblems.HighSparkGapSVP_V2 OpenProblems.HighSparkGraphCompiler
open OpenProblems.HighSparkGraphWires

theorem solution (n c : ℕ) (hn : 4 ≤ n) (hc : n ≤ c)
    (hvars : (n+c+1)^2 < 2^n) :
    ∃ (q N m τY τN k S : ℕ)
      (red : ThreeCNF n c → Matrix (Fin N) (Fin m) (ZMod q)),
      isPolyBitHighSparkSpec n c q N m τY τN k S red  := by
  obtain ⟨src⟩ := exists_dense_bounded_basis_source n c hn hc hvars
  obtain ⟨A,_,h⟩ := spec_of_bounded_basis n c (by omega) src
  exact ⟨_,_,_,_,_,_,_,_,h⟩
