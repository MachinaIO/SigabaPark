import Definitions.Def_Foundations_HashGameAverage
import CslibFrontier.Crypto.Primitives.IdealCipher.Compression

open Cslib Cslib.IdealCipher Cslib.Crypto.BlockCipherCompression

theorem Foundations.DaviesMeyer.adaptive_collision {K B : Type} [Fintype K] [DecidableEq K]
    [Fintype B] [Nonempty B] [DecidableEq B] [AddGroup B]
    (q : ℕ) (coins : PMF (CollisionFinder K B))
    (hq : ∀ a ∈ coins.support, OracleComp.IsQueryBounded a q) :
    (∀ a ∈ coins.support, OracleComp.IsQueryBounded (daviesMeyerCollisionProgram a) (q+2)) ∧
    (((coins.bind (collisionGame (daviesMeyer (K := K) (B := B)))) true).toReal ≤
      ((q+1)*(q+2) : ℝ) / Fintype.card B) := by sorry
