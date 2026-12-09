import Definitions.Def_Foundations_SaltedAdaptiveSecurity

open Foundations Foundations.SaltedAdaptiveSecurity SigabaNeo Cslib SaltedTargetRelay
open Foundations.SaltedTargetGame (Output)
open Foundations.MerkleSlotExtraction (test)
open Foundations.RandomizedDigestSign (input)

theorem solution (p : TCRHash.Params) (h : Impl TCRHash.sig) (S : W → ProbComp W)
    (verify : W → W → Bool) (A : ProbOracleComp Ch Output) (Q : ℕ) [NeZero Q] :
    let H := NativeSaltedSignature.digest p h
    let sign := fun r m => S (input H r m)
    let real := ProbOracleComp.runWith (honest p sign) A []
    let sig := ProbOracleComp.runWith (host S) (ProbOracleComp.simulate (forward p H) A) []
    (real.map (test (wins p H verify Q))) true ≤ (sig.map (test (baseWins H verify))) true +
      (Q:ENNReal)*(SaltedTargetGame.game p h (SaltedTargetGame.forger p sign A Q)) true := by
  exact Foundations.SaltedAdaptiveSecurity.advantage p h S verify A Q
