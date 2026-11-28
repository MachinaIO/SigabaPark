import Definitions.Def_WE_RefutationHybrid

open AdvancedEncryption.WE.RefutationHybrid

theorem AdvancedEncryption.WE.RefutationHybrid.tseitin_nand_iff {N : ℕ}
    (a b z : Bool) (σ : Fin N → Bool) (ia ib iz : Fin N) :
    (((a || z) && (b || z) && (!a || !b || !z)) = true ↔ z = !(a && b)) ∧
    (evalCNF σ (tseitinGateClauses ia ib iz) ↔ σ iz = !(σ ia && σ ib)) := by sorry
