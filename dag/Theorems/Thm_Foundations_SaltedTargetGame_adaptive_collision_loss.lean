import Definitions.Def_Foundations_SaltedTargetGame

open Foundations Foundations.SaltedTargetGame SigabaNeo Cslib SaltedTargetRelay MerkleSlotExtraction

theorem Foundations.SaltedTargetGame.adaptive_collision_loss (p : TCRHash.Params) (h : Impl TCRHash.sig) (sign : W → W → ProbComp W)
    (A : ProbOracleComp Ch Output) (Q : ℕ) [NeZero Q] :
    ((ProbOracleComp.runWith (honest p sign) A []).map (test (repeated p (NativeSaltedSignature.digest p h) Q))) true ≤
      (Q : ENNReal)*(game p h (forger p sign A Q)) true := by
  sorry
