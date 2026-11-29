import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

theorem OpenProblems.HighSparkGapSVP_V2.endpoints_and_sat_circuit_lift
    (n c : ℕ) (hn : 4 ≤ n) (hc : n ≤ c) :
    ∃ (q : ℕ) (Y D : Matrix (Fin (n*4)) (Fin (n+n)) (ZMod q)),
      q.Prime ∧ q ≤ 2 ^ (8*(n+c+1)) ∧ 2*(n*4) < q ∧
      hasSparkGt Y n ∧ hasSparkGt D n ∧
      isGapSVPYes Y (n*4) ∧ isGapSVPNo D (2*(n*4)) ∧
      ∀ (s : ℕ) (w : SmallConstWires (c*3*n*2) s) (b : Fin s),
        s ≤ 32 * (n+c+1)^4 →
        (∀ φ : ThreeCNF n c, isSatCNF φ → evalWires w (encodeCNF (q:=q) φ) b = 1) →
        (∀ φ : ThreeCNF n c, ¬isSatCNF φ → evalWires w (encodeCNF (q:=q) φ) b = 0) →
        ∃ (S : ℕ) (red : ThreeCNF n c → Matrix (Fin (n*4)) (Fin (n+n)) (ZMod q)),
          isPolyBitHighSparkSpec n c q (n*4) (n+n) (n*4) (2*(n*4)) n S red := by sorry
