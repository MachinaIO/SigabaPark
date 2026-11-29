import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

theorem OpenProblems.HighSparkGapSVP_V2.prefix_tree_sat_wires (n c q : ℕ) :
    ∃ (s : ℕ) (w : SmallConstWires (c*3*n*2) s) (b : Fin s),
      s + 12*c+2 = (19*c+4)*2^n ∧
      (∀ φ : ThreeCNF n c, isSatCNF φ → evalWires w (encodeCNF (q:=q) φ) b = 1) ∧
      (∀ φ : ThreeCNF n c, ¬isSatCNF φ → evalWires w (encodeCNF (q:=q) φ) b = 0) := by sorry
