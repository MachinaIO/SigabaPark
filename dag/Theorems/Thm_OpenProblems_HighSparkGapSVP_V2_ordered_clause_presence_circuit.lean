import Definitions.Def_ClauseRichPreprocessing

open OpenProblems.HighSparkGapSVP_V2

theorem OpenProblems.HighSparkGapSVP_V2.ordered_clause_presence_circuit (n : ℕ) :
    ∃ (rows : Fin ((2*n)^3) ≃ (Fin 3 → Fin n × Bool)), ∀ c : ℕ,
      ∃ (C : SmallConstCircuit (c*3*n*2) ((2*n)^3) (1+8*c*(2*n)^3)),
      (∀ (q : ℕ) (φ : ThreeCNF n c) i,
        evalWires C.wires (encodeCNF (q:=q) φ) (C.outputs i) =
          if orderedClausePresent φ (rows i) then 1 else 0) ∧
      (∀ (φ : ThreeCNF n c) (a : Fin n → Bool), evalCNF φ a ↔
        ∀ i, evalSmallConstCircuit C (encodeCNF (q:=2) φ) i = 1 → ∃ l, a ((rows i l).1) = (rows i l).2) := by sorry
