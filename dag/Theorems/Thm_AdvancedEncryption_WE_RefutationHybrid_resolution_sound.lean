import Definitions.Def_WE_RefutationHybrid

open AdvancedEncryption.WE.RefutationHybrid

theorem AdvancedEncryption.WE.RefutationHybrid.resolution_sound {N : ℕ}
    (F : List (Clause N)) (c : Clause N) (t : ℕ)
    (hder : ResDerivable F c t) :
    (∀ σ : Fin N → Bool, evalCNF σ F → evalClause σ c) ∧
    (c = [] → ∀ σ : Fin N → Bool, ¬ evalCNF σ F) := by sorry
