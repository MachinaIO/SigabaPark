import Definitions.Def_Foundations_MerkleCacheGame

open Foundations Foundations.MerkleCacheGame Cslib MerkleSlotSimulation MerkleIndexCache MerkleSlotExtraction
variable {I W C : Type} [DecidableEq I]

theorem solution (sign : I → W → C) (verify : I → W → C → Prop)
    (A : ProbOracleComp (Indexed I W C) (Out I W C)) (t : Cache I W C)
    (l s : Queries I W) (sub : s ⊆ l)
    (stored : ∀ i w c, t.lookup i = some (w,c) → (i,w)∈l ∧ c=sign i w) :
    ((ProbOracleComp.runWith (oracle sign) A l).map
        (test fun z => coherent z.2 ∧ wins verify z.1 z.2)) true ≤
      ((ProbOracleComp.runWith (oracle sign) (cached A t) s).map
        (test fun z => wins verify z.1.1 z.2)) true := by
  exact Foundations.MerkleCacheGame.compareRuns sign verify A t l s sub stored
