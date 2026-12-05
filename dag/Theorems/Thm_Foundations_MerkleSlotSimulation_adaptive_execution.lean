import Definitions.Def_Foundations_MerkleSlotSimulation

open Foundations Foundations.MerkleSlotSimulation Cslib IndexedSignatureTree MerkleTreeOracle
variable {I K S W C α : Type} [DecidableEq I]

theorem Foundations.MerkleSlotSimulation.adaptive_execution (pool : ℕ → K × S) (pk : K) (sk : S) (g : ℕ) (serial : K → W)
    (sign : S → I → W → C) (A : ProbOracleComp (SignReply I W K C) α) (seen : Visits I) :
    (ProbOracleComp.runWith (host sign sk) (driver pool pk g serial sign A seen) ()).map Prod.fst =
      ProbOracleComp.runWith (reference pool pk sk g serial sign) A seen := by
  sorry
