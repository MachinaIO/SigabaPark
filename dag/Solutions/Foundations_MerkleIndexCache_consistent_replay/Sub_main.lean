import Definitions.Def_Foundations_MerkleIndexCache

open Foundations Foundations.MerkleIndexCache Cslib MerkleSlotSimulation
variable {I W C α : Type} [DecidableEq I]

theorem solution (sign : I → W → C) (A : ProbOracleComp (Indexed I W C) α) (t : Cache I W C)
    (h : consistent sign A t) :
    (ProbOracleComp.runWith (model sign) A t).map Prod.fst =
      (ProbOracleComp.runWith (fun q (s : Unit) => PMF.pure (sign q.1 q.2,s)) A ()).map Prod.fst := by
  exact Foundations.MerkleIndexCache.transparent sign A t h
