import Definitions.Def_WE_RefutationHybrid

open AdvancedEncryption.WE.RefutationHybrid

theorem solution {N : ℕ}
    (a b z : Bool) (σ : Fin N → Bool) (ia ib iz : Fin N) :
    (((a || z) && (b || z) && (!a || !b || !z)) = true ↔ z = !(a && b)) ∧
    (evalCNF σ (tseitinGateClauses ia ib iz) ↔ σ iz = !(σ ia && σ ib)) := by
  constructor
  · cases a <;> cases b <;> cases z <;> decide
  · simp [evalCNF, evalClause, evalLit, tseitinGateClauses]
    generalize σ ia = x
    generalize σ ib = y
    generalize σ iz = w
    cases x <;> cases y <;> cases w <;> simp
