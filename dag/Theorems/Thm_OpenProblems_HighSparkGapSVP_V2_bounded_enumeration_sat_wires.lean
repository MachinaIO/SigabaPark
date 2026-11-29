import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

theorem OpenProblems.HighSparkGapSVP_V2.bounded_enumeration_sat_wires (n c q : ℕ) (hn : 4 ≤ n) (hc : n ≤ c)
    (hvars : 2^n ≤ (n+c+1)^2) :
    ∃ (s : ℕ) (w : SmallConstWires (c*3*n*2) s) (b : Fin s),
      s ≤ 32*(n+c+1)^4 ∧
      (∀ φ : ThreeCNF n c, isSatCNF φ → evalWires w (encodeCNF (q:=q) φ) b = 1) ∧
      (∀ φ : ThreeCNF n c, ¬isSatCNF φ → evalWires w (encodeCNF (q:=q) φ) b = 0) := by sorry
