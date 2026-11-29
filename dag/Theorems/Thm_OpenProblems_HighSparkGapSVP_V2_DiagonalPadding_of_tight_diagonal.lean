import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

theorem OpenProblems.HighSparkGapSVP_V2.DiagonalPadding.of_tight_diagonal
    (diag : ∀ c : ℕ, 4 ≤ c →
      ∃ (q N m τY τN k S : ℕ) (red : ThreeCNF c c → Matrix (Fin N) (Fin m) (ZMod q)),
        isPolyBitHighSparkSpec c c q N m τY τN k S red ∧
        q ≤ 2^(8*(c+5)) ∧ N ≤ 64*(c+5)^2 ∧ S ≤ 64*(c+5)^4) :
    ∀ (n c : ℕ), 4 ≤ n → n ≤ c →
      ∃ (q N m τY τN k S : ℕ) (red : ThreeCNF n c → Matrix (Fin N) (Fin m) (ZMod q)),
        isPolyBitHighSparkSpec n c q N m τY τN k S red := by sorry
