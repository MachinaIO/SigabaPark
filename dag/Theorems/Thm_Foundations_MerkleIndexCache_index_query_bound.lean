import Definitions.Def_Foundations_MerkleIndexCache

open Foundations Foundations.MerkleIndexCache Cslib MerkleSlotSimulation
variable {I W C α : Type} [DecidableEq I]

theorem Foundations.MerkleIndexCache.index_query_bound [Fintype I] (sign : I → W → C) (A : ProbOracleComp (Indexed I W C) α)
    (z : (α × Cache I W C) × List I) (h : z ∈ (ProbOracleComp.runWith (logged sign) (cached A []) []).support) :
    z.2.Nodup ∧ z.2.length ≤ Fintype.card I := by
  sorry
