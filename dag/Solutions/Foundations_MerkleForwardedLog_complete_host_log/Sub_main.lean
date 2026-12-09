import Definitions.Def_Foundations_MerkleForwardedLog

open Foundations Foundations.MerkleForwardedLog Cslib MerkleSlotSimulation MerkleTreeOracle MerkleTreePlantedNode MerkleIndexedForger
variable {I K S W C α : Type} [DecidableEq I]

theorem solution (pool : ℕ → K × S) (pk : K) (sk : S) (g : ℕ) (serial : K → W)
    (sign : S → I → W → C) (A : ProbOracleComp (SignReply I W K C) α) (past : Log I W) :
    ProbOracleComp.runWith (fun q t => PMF.pure (MerkleSlotRequests.logged sign sk q t))
      (driver pool pk g serial sign (record A past) (order past))
      (history (pubSlot pool pk g) serial g past) =
    (ProbOracleComp.runWith (reference pool pk sk g serial sign) (record A past) (order past)).map
      (fun z => (z,history (pubSlot pool pk g) serial g z.1.2)) := by
  exact Foundations.MerkleForwardedLog.joint pool pk sk g serial sign A past
