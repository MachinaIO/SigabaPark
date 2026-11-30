import Definitions.Def_Foundations_EnhancedSaltTarget

open Foundations Foundations.EnhancedSaltTarget SigabaNeo Cslib SaltedTargetRelay
open Foundations.SaltedTargetGame (Output)
open Foundations.MerkleSlotExtraction (test)

theorem solution (p : TCRHash.Params) (h : Impl TCRHash.sig) (sign : W → W → ProbComp W)
    (A : ProbOracleComp Ch Output) (Q : ℕ) [NeZero Q] :
    ((ProbOracleComp.runWith (honest p sign) A []).map (test (repeated p (NativeSaltedSignature.digest p h) Q))) true ≤
      (Q : ENNReal)*(game p h (forger p sign A Q)) true := by
  exact Foundations.EnhancedSaltTarget.loss p h sign A Q
